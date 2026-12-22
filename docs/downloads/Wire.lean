import Report
open Standards Witness

def encodeReport (p : Report) : Bytes :=
  BitVec.ofNat 8 p.i.val :: BitVec.ofNat 8 p.j.val ::
  (p.left ++ (p.right ++ (p.il ++ (p.ir ++ (p.jl ++ p.jr)))))

def parseReport : Bytes → Option Report
  | i :: j :: b =>
    if hi : i.toNat < 4 then
      if hj : j.toNat < 4 then
        let c := b.drop 64
        let d := c.drop 64
        let e := d.drop 4627
        let f := e.drop 4627
        let g := f.drop 4627
        if b.length = 18636 then
          some ⟨⟨_,hi⟩,⟨_,hj⟩,b.take 64,c.take 64,d.take 4627,e.take 4627,f.take 4627,g⟩
        else none
      else none
    else none
  | _ => none

theorem part_take {x : Bytes} (y : Bytes) {n : Nat} (h : x.length = n) :
    (x ++ y).take n = x := by rw [← h, List.take_left]
theorem part_drop {x : Bytes} (y : Bytes) {n : Nat} (h : x.length = n) :
    (x ++ y).drop n = y := by rw [← h, List.drop_left]

def sized (p : Report) : Prop := p.left.length = 64 ∧ p.right.length = 64 ∧
  p.il.length = 4627 ∧ p.ir.length = 4627 ∧ p.jl.length = 4627 ∧ p.jr.length = 4627

theorem wire_roundtrip (p : Report) (h : sized p) :
    parseReport (encodeReport p) = some p := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have idx : ∀ i : Id, (BitVec.ofNat 8 i.val).toNat = i.val := by decide +kernel
  simp only [encodeReport, parseReport, idx, Fin.isLt, dite_true, Fin.eta,
    List.length_append, a,b,c,d,e,f, part_drop _ a,part_drop _ b,part_drop _ c,
    part_drop _ d,part_drop _ e,part_take _ a,part_take _ b,part_take _ c,part_take _ d,part_take _ e]
  rfl

#print axioms wire_roundtrip

theorem full_width {raw pk slot c} (h : accept raw pk slot c = true)
    (i : Id) (w : witnessed raw pk slot c i) : (proofAt c i).length = 4627 := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨_,len⟩,_⟩,_⟩ := h
  obtain ⟨a,e,ne,_⟩ := w
  simp only [proofAt,e,receipt,List.length_take,List.length_drop,len]
  apply Nat.min_eq_left
  have hi : i.val < 4 := i.isLt
  have ha : a.val < 4 := a.isLt
  split <;> simp only [Fin.lt_def] at * <;> omega

theorem wire_complete {raw pk slot x y}
    (hx : accept raw pk slot x = true) (hy : accept raw pk slot y = true)
    (diff : commitment pk slot x.msg ≠ commitment pk slot y.msg) :
    ∃ p, buildReport pk slot x y = some p ∧
      parseReport (encodeReport p) = some p ∧ verifyReport raw pk slot p = true := by
  obtain ⟨p, hp, hv⟩ := report_complete hx hy diff
  refine ⟨p,hp,wire_roundtrip p ?_, hv⟩
  obtain ⟨i,j,he,_,⟨xi,yi⟩,xj,yj⟩ := extract_sound hx hy
  simp [buildReport,he,diff] at hp
  subst p
  exact ⟨by simp [commitment],by simp [commitment],full_width hx i xi,full_width hy i yi,
    full_width hx j xj,full_width hy j yj⟩
#print axioms wire_complete
