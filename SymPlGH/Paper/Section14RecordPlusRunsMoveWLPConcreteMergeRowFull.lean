module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeRow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteContentNodes

/-!
# The row of the merged content of the face beyond the unshaded doubled leaf (Lemma 14.11, proof of Lemma 14.23)

The content of the face beyond after the move for one term (`wlpContent`) is the juxtaposition of the emitted vector
and the rotated old content, closed along `U` and rotated by the letters of the new items and of the items after `U`
(`Record.wlpContent_eq`). On the expansions of a record `R` that extends the move it is the juxtaposition of the two
expansions followed by a row of steps (`MgItemsRunL`) on their target items and readings: the closing at the near and
the far side of `U`, which stand between the new items and the items after `U`, then the rotation that brings the
items before the far side of `U` to the front (`wlpMerge_row_some`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

namespace Record

variable (lk : LeafEmission) (r : Record) (d : ℕ)

/-- The record of the move with the program and the expressions of the emission. -/
def wlpC₀ : Record := { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }

/-- The form of the old content of the face beyond. -/
def wlpCρ : BVForm :=
  (r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
    ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩

/-- The form of the emitted vector. -/
def wlpCE : BVForm := (lk.forms r d).getLastD ⟨(r.wlpC₀ lk d).exprs.length - 1, none, none, 0⟩

/-- The rotation of the old content of the face beyond. -/
def wlpCX₁ : Record × BVForm := wlpRotStep ops (r.wlpC₀ lk d) (r.wlpCρ d) ((r.wlpPre d).map r.wlpItemPair)

/-- The juxtaposition of the emitted vector with the rotated old content. -/
def wlpCX₂ : Record × BVForm := wlpJuxtStep ops (r.wlpCX₁ ops lk d).1 (r.wlpCE lk d) (r.wlpCX₁ ops lk d).2

/-- The closing along `U`. -/
def wlpCX₃ (U : Option (ℕ × ℕ × Bool)) (new : List RItem) : Record × BVForm :=
  wlpCloseStep (r.wlpCX₂ ops lk d).1 (r.wlpCX₂ ops lk d).2 (itemsLetters (r.wlpC₀ lk d).program new) U

theorem wlpContent_eq (U : Option (ℕ × ℕ × Bool)) (new : List RItem) :
    wlpContent ops lk r d U new = wlpRotStep ops (r.wlpCX₃ ops lk d U new).1 (r.wlpCX₃ ops lk d U new).2
      ((new ++ r.wlpSuf d U).map r.wlpItemPair) := rfl

end Record

variable {s R : Record} (hp : R.program = s.program) (hT : R.WellTyped K)

include hp hT in
/-- **The row of the merged content with `U`** (see the head of the file). -/
theorem wlpMerge_row_some (hF : Cat.FlatCat) (hB : Backward s.program) {lk : LeafEmission} {r : Record} {d : ℕ}
    {k p : ℕ} {inv : Bool} {new pre : List RItem}
    (hx : WlpExt (wlpContent ops lk r d (some (k, p, inv)) new).1 R)
    {XB XD : CExpr P.R.signature} {tB tD : List Item}
    (hXB : Record.ExpAt Cat K R (r.wlpCE lk d).node XB tB) (hXD : Record.ExpAt Cat K R (r.wlpCX₁ ops lk d).2.node XD tD)
    (hBl : (r.wlpCE lk d).node < (r.wlpCX₁ ops lk d).1.exprs.length)
    (hDl : (r.wlpCX₁ ops lk d).2.node < (r.wlpCX₁ ops lk d).1.exprs.length)
    (hcr : (k, p) ∈ Record.crossingItems s) (hpl : p < (r.wlpCX₂ ops lk d).1.program.length)
    (hword : (R.program.word (if inv then p else (r.wlpCX₂ ops lk d).1.program.length)).length =
      (s.program.word p).length)
    (hab : (s.itemWord ⟨k, some false, p⟩ ++ s.itemWord ⟨k, some true, p⟩).length = 2 * (s.program.word p).length)
    (hpos : itemsLetters (r.wlpC₀ lk d).program new = (new.flatMap s.itemWord).length)
    (hk₃ : (itemsString (r.wlpCX₃ ops lk d (some (k, p, inv)) new).1.program
      ((new ++ r.wlpSuf d (some (k, p, inv))).map r.wlpItemPair)).length =
        ((new ++ r.wlpSuf d (some (k, p, inv))).flatMap s.itemWord).length) :
    ∃ (ss : List MgStep) (x' : CExpr P.R.signature) (t' : List Item),
      MgItemsRunL Cat s (.tensor XB XD) (tB ++ tD)
        (new ++ ⟨k, some false, p⟩ :: ⟨k, some true, p⟩ :: (r.wlpSuf d (some (k, p, inv)) ++ pre)) ss x' t'
        (pre ++ (new ++ r.wlpSuf d (some (k, p, inv)))) ∧
      Record.ExpAt Cat K R (wlpContent ops lk r d (some (k, p, inv)) new).2.node x' t' ∧
      (∀ st ∈ ss, ∀ tt, st.close = some tt → st.key = k ∧ st.node = p ∧
        tt.2.1 = (Cat.flatAddr s.program (if inv then p else (r.wlpCX₂ ops lk d).1.program.length), true)) ∧
      (ss.filter fun st => st.close.isSome).map MgStep.key = [k] ∧
      ∃ Ayb rest, ss = ⟨none, some Ayb, k, p⟩ :: rest ∧ ∀ st ∈ rest, st.close = none := by
  set x₁ := r.wlpCX₁ ops lk d with hx₁
  set x₂ := r.wlpCX₂ ops lk d with hx₂
  set x₃ := r.wlpCX₃ ops lk d (some (k, p, inv)) new with hx₃
  set suf := r.wlpSuf d (some (k, p, inv)) with hsuf
  obtain ⟨hJn, hJe, hJl⟩ := wlpJuxtStep_juxt ops x₁.1 (r.wlpCE lk d) x₁.2
  obtain ⟨hCn', hCe', hCp', hCl'⟩ := wlpCloseStep_close x₂.1 x₂.2 (itemsLetters (r.wlpC₀ lk d).program new) k p inv
  have hCn : x₃.2.node = x₂.1.exprs.length + 1 := hCn'
  have hCe : x₃.1.exprs[x₂.1.exprs.length + 1]? =
      some (.close x₂.2.node (itemsLetters (r.wlpC₀ lk d).program new) (if inv then p else x₂.1.program.length)) := hCe'
  have hCp : x₃.1.program = x₂.1.program ++ (if inv then [] else [.dual p]) := hCp'
  have hCl : x₃.1.exprs.length = x₂.1.exprs.length + 2 := hCl'
  -- the extensions up to `R`
  obtain ⟨⟨mp₄, hmp₄⟩, ⟨me₄, hme₄⟩⟩ := hx
  have hc₄ : wlpContent ops lk r d (some (k, p, inv)) new =
      wlpRotStep ops x₃.1 x₃.2 ((new ++ suf).map r.wlpItemPair) := rfl
  obtain ⟨⟨mp₃, hmp₃⟩, ⟨me₃, hme₃⟩⟩ := wlpRotStep_ext ops x₃.1 x₃.2 ((new ++ suf).map r.wlpItemPair)
  have hm₃ : R.exprs = x₃.1.exprs ++ (me₃ ++ me₄) := by
    rw [hme₄, hc₄, hme₃, List.append_assoc]
  have hx₂l : x₂.1.exprs.length = x₁.1.exprs.length + 5 := hJl
  have hm₂ : ∃ m, R.exprs = x₂.1.exprs ++ m := by
    obtain ⟨-, ⟨me, hme⟩⟩ := wlpCloseStep_ext x₂.1 x₂.2 (itemsLetters (r.wlpC₀ lk d).program new) (some (k, p, inv))
    exact ⟨me ++ (me₃ ++ me₄), by rw [hm₃, show x₃.1.exprs = x₂.1.exprs ++ me from hme, List.append_assoc]⟩
  obtain ⟨m₂, hm₂⟩ := hm₂
  -- the juxtaposition
  have hJ : R.exprs[x₁.1.exprs.length + 4]? = some (.juxt (r.wlpCE lk d).node x₁.2.node) := by
    rw [hm₂, List.getElem?_append_left (by omega)]; exact hJe
  have hEJ := wlpRow_juxt hp hJ (by omega) (by omega) hXB.1 hXD.1 hXB.2 hXD.2
  -- the closing
  have hCR : R.exprs[x₂.1.exprs.length + 1]? =
      some (.close (x₁.1.exprs.length + 4) (itemsLetters (r.wlpC₀ lk d).program new)
        (if inv then p else x₂.1.program.length)) := by
    have hJn' : x₂.2.node = x₁.1.exprs.length + 4 := hJn
    rw [hm₃, List.getElem?_append_left (by rw [hCl]; omega), hCe, hJn']
  have hp₀ : (if inv then p else x₂.1.program.length) < R.program.length := by
    rw [hmp₄, hc₄, hmp₃, hCp]
    cases inv <;> simp <;> omega
  obtain ⟨Ayb, t₁, hrun₁, hE₁, hy₁⟩ := wlpRow_close hp hT hF hB hCR (by omega) hp₀ hword hcr hEJ
    (X₁ := new) (X₂ := suf ++ pre) hpos hab
  have hkey : ∀ st ∈ [(⟨none, some Ayb, k, p⟩ : MgStep)], ∀ tt, st.close = some tt → st.key = k ∧ st.node = p ∧
      tt.2.1 = (Cat.flatAddr s.program (if inv then p else x₂.1.program.length), true) := by
    intro st hst tt htt
    rw [List.mem_singleton] at hst
    subst hst
    cases htt
    exact ⟨rfl, rfl, hy₁⟩
  -- the rotation
  rcases hL : (new ++ suf).map r.wlpItemPair with _ | ⟨y, l⟩
  · have hns : new ++ suf = [] := List.map_eq_nil_iff.mp hL
    have hc : (wlpContent ops lk r d (some (k, p, inv)) new).2.node = x₂.1.exprs.length + 1 := by
      rw [hc₄, hL, wlpRotStep_nil]; exact hCn
    refine ⟨[⟨none, some Ayb, k, p⟩], _, t₁, ?_, by rw [hc]; exact hE₁, hkey, rfl, Ayb, [], rfl, by simp⟩
    rw [show pre ++ (new ++ suf) = new ++ (suf ++ pre) by rw [hns, List.append_nil, ← List.append_assoc, hns,
      List.nil_append]]
    exact hrun₁
  · obtain ⟨hRn, hRe⟩ := wlpRotStep_rotate ops x₃.1 x₃.2 y l
    have hc : (wlpContent ops lk r d (some (k, p, inv)) new).2.node = x₃.1.exprs.length + 4 := by
      rw [hc₄, hL]; exact hRn
    have hRR : R.exprs[x₃.1.exprs.length + 4]? =
        some (.rotate x₃.2.node (itemsString x₃.1.program (y :: l)).length) := by
      have hlt := (List.getElem?_eq_some_iff.mp hRe).1
      have e4 : (wlpContent ops lk r d (some (k, p, inv)) new).1 = (wlpRotStep ops x₃.1 x₃.2 (y :: l)).1 := by
        rw [hc₄, hL]
      rw [hme₄, e4, List.getElem?_append_left hlt]
      exact hRe
    rw [hCn] at hRR
    obtain ⟨YC, t₂, hrun₂, hE₂⟩ := wlpRow_rot hp hT hRR (by omega) hE₁ (A := new ++ suf) (Y := pre)
      (by rw [← hL, hk₃])
    refine ⟨[⟨none, some Ayb, k, p⟩, ⟨some YC, none, 0, 0⟩], _, t₂, ?_, by rw [hc]; exact hE₂, ?_, rfl, Ayb,
      [⟨some YC, none, 0, 0⟩], rfl, by simp⟩
    · have hrun₂' : MgItemsRunL Cat s (.comp (.tensor XB XD) (Cat.capStepM s.program Ayb.1 Ayb.2.1 Ayb.2.2)) t₁
          (new ++ (suf ++ pre)) [⟨some YC, none, 0, 0⟩] (Cat.rotE s.program
            (.comp (.tensor XB XD) (Cat.capStepM s.program Ayb.1 Ayb.2.1 Ayb.2.2)) YC.1 YC.2) t₂
          (pre ++ (new ++ suf)) := by
        rw [← List.append_assoc]; exact hrun₂
      exact hrun₁.append hrun₂'
    · intro st hst tt htt
      rcases List.mem_cons.mp hst with rfl | hst
      · cases htt; exact ⟨rfl, rfl, hy₁⟩
      · rw [List.mem_singleton] at hst; subst hst; cases htt

include hp hT in
/-- **The row of the merged content without `U`**: the rotation alone. -/
theorem wlpMerge_row_none {lk : LeafEmission} {r : Record} {d : ℕ} {new pre : List RItem}
    (hx : WlpExt (wlpContent ops lk r d none new).1 R)
    {XB XD : CExpr P.R.signature} {tB tD : List Item}
    (hXB : Record.ExpAt Cat K R (r.wlpCE lk d).node XB tB) (hXD : Record.ExpAt Cat K R (r.wlpCX₁ ops lk d).2.node XD tD)
    (hBl : (r.wlpCE lk d).node < (r.wlpCX₁ ops lk d).1.exprs.length)
    (hDl : (r.wlpCX₁ ops lk d).2.node < (r.wlpCX₁ ops lk d).1.exprs.length)
    (hk₃ : (itemsString (r.wlpCX₂ ops lk d).1.program ((new ++ r.wlpSuf d none).map r.wlpItemPair)).length =
        ((new ++ r.wlpSuf d none).flatMap s.itemWord).length) :
    ∃ (ss : List MgStep) (x' : CExpr P.R.signature) (t' : List Item),
      MgItemsRunL Cat s (.tensor XB XD) (tB ++ tD) (new ++ (r.wlpSuf d none ++ pre)) ss x' t'
        (pre ++ (new ++ r.wlpSuf d none)) ∧
      Record.ExpAt Cat K R (wlpContent ops lk r d none new).2.node x' t' ∧
      (∀ st ∈ ss, st.close = none) := by
  set x₁ := r.wlpCX₁ ops lk d with hx₁
  set x₂ := r.wlpCX₂ ops lk d with hx₂
  set suf := r.wlpSuf d none with hsuf
  obtain ⟨hJn, hJe, hJl⟩ := wlpJuxtStep_juxt ops x₁.1 (r.wlpCE lk d) x₁.2
  obtain ⟨⟨mp₄, hmp₄⟩, ⟨me₄, hme₄⟩⟩ := hx
  have hc₄ : wlpContent ops lk r d none new = wlpRotStep ops x₂.1 x₂.2 ((new ++ suf).map r.wlpItemPair) := rfl
  obtain ⟨-, ⟨me₃, hme₃⟩⟩ := wlpRotStep_ext ops x₂.1 x₂.2 ((new ++ suf).map r.wlpItemPair)
  have hm₂ : R.exprs = x₂.1.exprs ++ (me₃ ++ me₄) := by rw [hme₄, hc₄, hme₃, List.append_assoc]
  have hJn' : x₂.2.node = x₁.1.exprs.length + 4 := hJn
  have hJl' : x₂.1.exprs.length = x₁.1.exprs.length + 5 := hJl
  have hJ : R.exprs[x₁.1.exprs.length + 4]? = some (.juxt (r.wlpCE lk d).node x₁.2.node) := by
    rw [hm₂, List.getElem?_append_left (by rw [hJl']; omega)]; exact hJe
  have hEJ := wlpRow_juxt hp hJ (by omega) (by omega) hXB.1 hXD.1 hXB.2 hXD.2
  rcases hL : (new ++ suf).map r.wlpItemPair with _ | ⟨y, l⟩
  · have hns : new ++ suf = [] := List.map_eq_nil_iff.mp hL
    have hc : (wlpContent ops lk r d none new).2.node = x₂.2.node := by rw [hc₄, hL, wlpRotStep_nil]
    refine ⟨[], _, tB ++ tD, ?_, by rw [hc, hJn']; exact hEJ, by simp⟩
    obtain ⟨hn, hsf⟩ := List.append_eq_nil_iff.mp hns
    rw [hn, hsf]; simpa using MgItemsRunL.nil (Cat := Cat) (r := s) (.tensor XB XD) (tB ++ tD) pre
  · obtain ⟨hRn, hRe⟩ := wlpRotStep_rotate ops x₂.1 x₂.2 y l
    have hc : (wlpContent ops lk r d none new).2.node = x₂.1.exprs.length + 4 := by rw [hc₄, hL]; exact hRn
    have hRR : R.exprs[x₂.1.exprs.length + 4]? =
        some (.rotate x₂.2.node (itemsString x₂.1.program (y :: l)).length) := by
      have hlt := (List.getElem?_eq_some_iff.mp hRe).1
      have e4 : (wlpContent ops lk r d none new).1 = (wlpRotStep ops x₂.1 x₂.2 (y :: l)).1 := by rw [hc₄, hL]
      rw [hme₄, e4, List.getElem?_append_left hlt]
      exact hRe
    rw [hJn'] at hRR
    obtain ⟨YC, t₂, hrun₂, hE₂⟩ := wlpRow_rot hp hT hRR (by omega) hEJ (A := new ++ suf) (Y := pre)
      (by rw [← hL, hk₃])
    refine ⟨[⟨some YC, none, 0, 0⟩], _, t₂, ?_, by rw [hc]; exact hE₂, ?_⟩
    · rw [← List.append_assoc]; exact hrun₂
    · intro st hst; rw [List.mem_singleton] at hst; subst hst; rfl

end SymPlGH.Paper.Section14Record
