"""Exercise the offline and Pages-style release with Playwright Chromium."""
import os, threading
from pathlib import Path
from http.server import ThreadingHTTPServer,SimpleHTTPRequestHandler
from urllib.parse import urlsplit
from playwright.sync_api import sync_playwright
root=Path(__file__).resolve().parents[1]
if not Path(os.getenv("TMPDIR","/tmp")).is_dir(): os.environ["TMPDIR"]=str(root)
site=root/'docs'
class Pages(SimpleHTTPRequestHandler):
    def translate_path(self,path):
        url=urlsplit(path).path
        if not url.startswith('/gyre-bridge/'): return str(site/'missing')
        file=(site/url[len('/gyre-bridge/'):]).resolve()
        return str(file if file.is_relative_to(site) else site/'missing')
    def log_message(self,*_): pass

def test(browser,url,w):
    page=browser.new_page(viewport={'width':w,'height':900},reduced_motion='reduce')
    page.set_default_timeout(5000)
    errors=[]
    page.on('pageerror',lambda e:errors.append(str(e)))
    page.on('response',lambda r:errors.append(r.url) if r.status>=400 else None)
    page.on('request',lambda r:errors.append(r.url) if urlsplit(r.url).hostname not in [None,'127.0.0.1'] else None)
    page.goto(url)
    page.evaluate("document.fonts.ready")
    def fits():
        assert page.evaluate('document.body.scrollWidth <= innerWidth'), (url,w)
    fits()
    page.locator('a.btn').first.click()
    for kind,file,expected in [('file','Wire.lean','All nine'),('report','conflict/report.bin','Four signatures')]:
        page.locator(f'[data-mode="{kind}"]').click()
        page.locator('#run').click()
        assert page.inner_text('#result').startswith(expected)
        page.check('#tamper')
        page.click('#run')
        assert page.locator('#checks .bad').count()==1
        page.set_input_files('#local',str(root/file))
        page.wait_for_function('document.querySelector("#result").textContent.startsWith("Using")')
        page.click('#run')
        assert page.inner_text('#result').startswith(expected)
        page.click('#reset')
    for i in range(4):
        for j in range(4):
            page.select_option('#a',str(i))
            page.select_option('#b',str(j))
            assert page.locator('#members tr.active').count()==(3 if i==j else 2)
    with page.expect_download() as dl:
        page.locator('a[download][href$=".zip"]').click()
    assert Path(dl.value.path()).read_bytes()==(site/'downloads/GyreBridge-Verify.zip').read_bytes()
    if w<=760: page.click('.menu')
    page.click('#links a[href="guide.html"]')
    page.evaluate("document.fonts.ready")
    fits()
    page.locator('pre button').first.click()
    page.wait_for_function("document.querySelector('pre button').textContent !== 'Copy'")
    assert not errors, errors
    page.close()
    print('PASS',urlsplit(url).scheme,w,flush=True)

with sync_playwright() as pw, ThreadingHTTPServer(('127.0.0.1',0),Pages) as server:
    threading.Thread(target=server.serve_forever,daemon=True).start()
    browser=pw.chromium.launch(executable_path=os.environ.get('CHROMIUM'))
    for base in [(site/'index.html').as_uri(),f'http://127.0.0.1:{server.server_port}/gyre-bridge/']:
        for w in [390,1360]:test(browser,base,w)
    browser.close()
    server.shutdown()
