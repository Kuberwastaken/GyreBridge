const $ = (id) => document.getElementById(id);
const menu = document.querySelector(".menu");
function closeMenu() {
  menu.setAttribute("aria-expanded", "false");
}
menu.onclick = () =>
  menu.setAttribute("aria-expanded", String(menu.getAttribute("aria-expanded") !== "true"));
$("links").onclick = closeMenu;
document.addEventListener("keydown", (e) => {
  if (e.key === "Escape") closeMenu();
});
for (const pre of document.querySelectorAll("pre")) {
  const btn = document.createElement("button"),
    text = pre.innerText.trim();
  btn.textContent = "Copy";
  btn.onclick = async () => {
    try {
      await navigator.clipboard.writeText(text);
      btn.textContent = "Copied";
    } catch {
      const r = document.createRange();
      r.selectNodeContents(pre.querySelector("code"));
      getSelection().removeAllRanges();
      getSelection().addRange(r);
      btn.textContent = "Selected";
    }
    setTimeout(() => (btn.textContent = "Copy"), 2000);
  };
  pre.append(btn);
}
if ($("run")) {
  let mode = "file",
    loaded = null;
  const status = (msg, state = "") => {
    $("result").textContent = msg;
    $("result").className = state;
  };
  function rows(values = []) {
    const labels =
      mode === "file"
        ? ["Root and leaf signatures", "Six member approvals", "Artifact signature"]
        : [
            "Two keys and two distinct commitments",
            "Member A · both signatures",
            "Member B · both signatures",
          ];
    $("checks").replaceChildren(
      ...labels.map((l, i) => {
        const row = document.createElement("div"),
          tag = document.createElement("span");
        row.textContent = l;
        tag.className = values[i] === undefined ? "" : values[i] ? "ok" : "bad";
        tag.textContent = values[i] === undefined ? "Pending" : values[i] ? "Passed" : "Failed";
        row.append(tag);
        return row;
      }),
    );
  }
  function clear() {
    rows();
    status("Ready to verify");
  }
  function reset(next = mode) {
    mode = next;
    loaded = null;
    $("local").value = "";
    $("tamper").checked = false;
    clear();
    document
      .querySelectorAll("[data-mode]")
      .forEach((t) => t.setAttribute("aria-pressed", String(t.dataset.mode === mode)));
    const name = mode === "file" ? "Wire.lean" : "report.bin";
    $("filename").textContent = name;
    $("fileinfo").textContent =
      mode === "file" ? "2,774 bytes · Lean proof source" : "18,638 bytes · Synthetic conflict";
    $("download").href = "downloads/" + name;
    $("download").hidden = false;
  }
  document.querySelectorAll("[data-mode]").forEach((t) => (t.onclick = () => reset(t.dataset.mode)));
  $("reset").onclick = () => reset();
  $("tamper").onchange = clear;
  $("openReport").onclick = () => reset("report");
  $("local").onchange = async (e) => {
    const file = e.target.files[0];
    if (!file) return;
    reset();
    if (file.size > 1048576) {
      status("Choose a file up to 1 MiB.", "bad");
      return;
    }
    try {
      loaded = new Uint8Array(await file.arrayBuffer());
      $("filename").textContent = file.name;
      $("fileinfo").textContent = file.size + " bytes · Local copy";
      $("download").hidden = true;
      status("Using the bundled signatures and public keys.");
    } catch {
      reset();
      status("Could not read the local file.", "bad");
    }
  };
  $("run").onclick = () => {
    try {
      const file = mode === "file",
        content = loaded ? loaded.slice() : gyre.bytes(file ? "artifact" : "conflict/report.bin");
      if ($("tamper").checked && content.length) content[content.length - 1] ^= 1;
      const checks = file ? gyre.verifyFile(content) : gyre.verifyReport(content);
      rows(checks);
      const good = checks.every(Boolean);
      status(
        good
          ? file
            ? "All nine signatures verified."
            : "Four signatures verified on two commitments."
          : "Verification failed. Check the highlighted rows.",
        good ? "ok" : "bad",
      );
    } catch {
      rows();
      status("Verification could not run. Reset and try again.", "bad");
    }
  };
  for (const id of ["a", "b"]) for (let i = 0; i < 4; i++) $(id).add(new Option("Member " + i, i));
  $("a").value = "3";
  $("b").value = "2";
  function quorum() {
    const a = +$("a").value,
      b = +$("b").value,
      common = [];
    $("members").innerHTML = [0, 1, 2, 3]
      .map((i) => {
        const active = i !== a && i !== b;
        if (active) common.push(i);
        return (
          '<tr class="' +
          (active ? "active" : "") +
          '"><td>Member ' +
          i +
          "</td>" +
          [a, b].map((n) => "<td>" + (n === i ? "Absent" : "Approved") + "</td>").join("") +
          "</tr>"
        );
      })
      .join("");
    $("common").textContent =
      "Members " +
      common.join(", ") +
      " approved both. The report uses " +
      common.slice(0, 2).join(" and ") +
      ".";
  }
  $("a").onchange = $("b").onchange = quorum;
  quorum();
  reset();
}
