module

public import SymPlGH.Even.Direct.JunctionOwnerLabels
public import SymPlGH.Even.Direct.White.WhitePetalFuseTable
public import SymPlGH.Even.Direct.White.WhitePetalFuseNorm

/-!
# The recipes of the fusion typed by labels

Lemma 14.34 (: every owner recipe is typed by the
labels of its ports). A recipe is typed by labels from `S` to `P` (`Expr.LabelsTyped`) when a labelling of its word
occurrences is typed with source `S` and target `P`; an owner recipe typed by the labels `P` of its ports is one typed
from the empty word to `P` (`Expr.labelsTyped_iff_ownerTyped`). Typings by labels compose along composites and tensor
products (`Expr.LabelsTyped.comp`, `Expr.LabelsTyped.tensor`); identities, genuine cups and caps carry any labels of the
lengths of their words, cups and caps with their duals; a coupon with no table source carries any labels, and the
transport continues the letters it copies (`Expr.labelsTyped_transport`).

The pieces the fusion writes carry the labels of their words: the identities of a list of words
(`labelsTyped_idsE`), the rotation of an output word past the input (`labelsTyped_rotPastE`), a cap at a position of the
output (`labelsTyped_capAtE`), the bends (`labelsTyped_bendE`, `labelsTyped_bendInE`, `labelsTyped_bendOutE`), the bent
transport (`ReplayTable.labelsTyped_tauE`), which carries the labels of the word it crosses and any labels on the
currents, and the splitting of a current (`ReplayTable.labelsTyped_currentSplitE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A recipe typed by labels from `S` to `P`** (Lemma 14.34): a labelling of its word occurrences, typed, with source
`S` and target `P`. -/
def LabelsTyped (e : SymPlGH.Record.Direct.Expr) (S P : List LabelSeg) : Prop :=
  ∃ lab : List Bool → List LabelSeg, e.LabelTypedOcc lab ws listOne tsrc ∧ e.lblSrcOcc lab = S ∧ e.lblTgtOcc lab = P

/-- The labelling of a composite or a tensor product from the labellings of its two arms. -/
def joinLab (l₁ l₂ : List Bool → List LabelSeg) : List Bool → List LabelSeg
  | false :: π => l₁ π
  | true :: π => l₂ π
  | [] => []

variable {ws listOne tsrc}

/-- A typing by labels passes to equal ends. -/
theorem LabelsTyped.cast {e : SymPlGH.Record.Direct.Expr} {S P S' P' : List LabelSeg}
    (h : e.LabelsTyped ws listOne tsrc S P) (hS : S = S') (hP : P = P') : e.LabelsTyped ws listOne tsrc S' P' := by
  subst hS hP
  exact h

/-- **Typings by labels compose along a composite** whose middle labels agree. -/
theorem LabelsTyped.comp {f g : SymPlGH.Record.Direct.Expr} {S M P : List LabelSeg}
    (hf : f.LabelsTyped ws listOne tsrc S M) (hg : g.LabelsTyped ws listOne tsrc M P) :
    (Expr.comp f g).LabelsTyped ws listOne tsrc S P := by
  obtain ⟨lf, tf, sf, gf⟩ := hf
  obtain ⟨lg, tg, sg, gg⟩ := hg
  refine ⟨joinLab lf lg, ⟨tf, tg, ?_⟩, sf, gg⟩
  show f.lblTgtOcc lf = g.lblSrcOcc lg
  rw [gf, sg]

/-- **Typings by labels juxtapose along a tensor product.** -/
theorem LabelsTyped.tensor {f g : SymPlGH.Record.Direct.Expr} {S₁ P₁ S₂ P₂ : List LabelSeg}
    (hf : f.LabelsTyped ws listOne tsrc S₁ P₁) (hg : g.LabelsTyped ws listOne tsrc S₂ P₂) :
    (Expr.tensor f g).LabelsTyped ws listOne tsrc (S₁ ++ S₂) (P₁ ++ P₂) := by
  obtain ⟨lf, tf, sf, gf⟩ := hf
  obtain ⟨lg, tg, sg, gg⟩ := hg
  refine ⟨joinLab lf lg, ⟨tf, tg⟩, ?_, ?_⟩
  · show f.lblSrcOcc lf ++ g.lblSrcOcc lg = _
    rw [sf, sg]
  · show f.lblTgtOcc lf ++ g.lblTgtOcc lg = _
    rw [gf, gg]

/-- **A typing of a composite splits at its middle labels.** -/
theorem LabelsTyped.comp_inv {f g : SymPlGH.Record.Direct.Expr} {S P : List LabelSeg}
    (h : (Expr.comp f g).LabelsTyped ws listOne tsrc S P) :
    ∃ M, f.LabelsTyped ws listOne tsrc S M ∧ g.LabelsTyped ws listOne tsrc M P := by
  obtain ⟨lab, ⟨tf, tg, eq⟩, hs, ht⟩ := h
  exact ⟨_, ⟨fun π => lab (false :: π), tf, hs, rfl⟩, ⟨fun π => lab (true :: π), tg, eq.symm, ht⟩⟩

/-- **A typing of a tensor product splits into typings of its two arms.** -/
theorem LabelsTyped.tensor_inv {f g : SymPlGH.Record.Direct.Expr} {S P : List LabelSeg}
    (h : (Expr.tensor f g).LabelsTyped ws listOne tsrc S P) :
    ∃ S₁ S₂ P₁ P₂, S = S₁ ++ S₂ ∧ P = P₁ ++ P₂ ∧ f.LabelsTyped ws listOne tsrc S₁ P₁ ∧
      g.LabelsTyped ws listOne tsrc S₂ P₂ := by
  obtain ⟨lab, ⟨tf, tg⟩, hs, ht⟩ := h
  exact ⟨_, _, _, _, hs.symm, ht.symm, ⟨fun π => lab (false :: π), tf, rfl, rfl⟩,
    ⟨fun π => lab (true :: π), tg, rfl, rfl⟩⟩

/-- **A typed coupon carries as many labels as its words have letters.** -/
theorem LabelsTyped.coupon_len {l s t : ℕ} {S P : List LabelSeg}
    (h : (Expr.coupon l s t).LabelsTyped ws listOne tsrc S P) :
    S.length = (ws.word s).length ∧ P.length = (ws.word t).length := by
  obtain ⟨lab, ⟨hs, ht, -⟩, rfl, rfl⟩ := h
  exact ⟨hs, ht⟩

variable (ws listOne tsrc)

/-- **An identity carries any labels of the length of its word.** -/
theorem labelsTyped_identity (w : ℕ) {L : List LabelSeg} (hL : L.length = (ws.word w).length) :
    (Expr.identity w).LabelsTyped ws listOne tsrc L L :=
  ⟨fun _ => L, hL, rfl, rfl⟩

/-- **A genuine cup carries any labels of the length of its word, and their duals.** -/
theorem labelsTyped_cup (w : ℕ) {L : List LabelSeg} (hL : L.length = (ws.word w).length) :
    (Expr.cup w).LabelsTyped ws listOne tsrc [] (L ++ dualLabels L) :=
  ⟨fun _ => L, hL, rfl, rfl⟩

/-- **A genuine cap carries any labels of the length of its word, and their duals.** -/
theorem labelsTyped_cap (w : ℕ) {L : List LabelSeg} (hL : L.length = (ws.word w).length) :
    (Expr.cap w).LabelsTyped ws listOne tsrc (dualLabels L ++ L) [] :=
  ⟨fun _ => L, hL, rfl, rfl⟩

/-- **A coupon with no table source carries any labels of the lengths of its words.** -/
theorem labelsTyped_coupon (l s t : ℕ) {S P : List LabelSeg} (hS : S.length = (ws.word s).length)
    (hP : P.length = (ws.word t).length) (free : listOne l = true → ∀ n m j, tsrc l n m j = none) :
    (Expr.coupon l s t).LabelsTyped ws listOne tsrc S P := by
  refine ⟨fun π => if π = [true] then P else S, ⟨by simpa using hS, by simpa using hP, fun hl j _ i hi => ?_⟩,
    by simp [lblSrcOcc], by simp [lblTgtOcc]⟩
  rw [free hl] at hi
  cases hi

/-- **The transport continues the letters it copies**: on the input `X (M, false)` and the output `(M', false) X` it
carries the labels of `X` from the input to the output, and any labels on the two currents. -/
theorem labelsTyped_transport (l a b : ℕ) {LX : List LabelSeg} {c d : LabelSeg}
    (hl : listOne l = true → ∀ n m j, tsrc l n m j = if j = 0 then none else some (j - 1))
    (ha : (LX ++ [c]).length = (ws.word a).length) (hb : (d :: LX).length = (ws.word b).length) :
    (Expr.coupon l a b).LabelsTyped ws listOne tsrc (LX ++ [c]) (d :: LX) := by
  refine ⟨fun π => if π = [true] then d :: LX else LX ++ [c], ⟨by simpa using ha, by simpa using hb,
    fun h1 j hj i hi => ?_⟩, by simp [lblSrcOcc], by simp [lblTgtOcc]⟩
  simp only [List.cons.injEq, and_true, ite_true, reduceCtorEq, ite_false] at hj hi ⊢
  rw [hl h1] at hi
  rcases j with _ | j
  · simp at hi
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Option.some.injEq] at hi
    subst i
    have hjX : j < LX.length := by simpa using hj
    have hjX' : j < (LX ++ [c]).length := by simp; omega
    split_ifs
    simp [List.getElem?_append_left hjX]

end Expr

section Pieces

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The identities of a list of words carry any labels of the length of their concatenation.** -/
theorem labelsTyped_idsE {e₀ : ℕ} (empty : ws.word e₀ = []) :
    ∀ (as : List ℕ) {L : List LabelSeg}, L.length = (as.flatMap ws.word).length →
      (idsE e₀ as).LabelsTyped ws listOne tsrc L L
  | [], L, hL => Expr.labelsTyped_identity ws listOne tsrc e₀ (by rw [empty]; simpa using hL)
  | a :: as, L, hL => by
      have hL' : L.length = (ws.word a).length + (as.flatMap ws.word).length := by simpa using hL
      have h := (Expr.labelsTyped_identity ws listOne tsrc a (L := L.take (ws.word a).length)
        (by rw [List.length_take]; omega)).tensor
        (labelsTyped_idsE empty as (L := L.drop (ws.word a).length) (by rw [List.length_drop]; omega))
      rw [List.take_append_drop] at h
      exact h

/-- **The rotation of the first output word of a map past its input carries the labels** (Section 14): with `T` from
the input `U'` and the dual `Q` of the first output word `P` to the dual of `P` and the input `U` of `J`, and `J` from
`U` to `P R`, the rotation reads `U'` and writes `R` and the dual of `Q`. -/
theorem labelsTyped_rotPastE {e₀ a a' : ℕ} {us rs : List ℕ} {T J : SymPlGH.Record.Direct.Expr}
    {LU' LQ LP LU LR : List LabelSeg} (empty : ws.word e₀ = []) (hQ : LQ.length = (ws.word a').length)
    (hP : LP.length = (ws.word a).length) (hlen : (ws.word a').length = (ws.word a).length)
    (hU' : LU'.length = (us.flatMap ws.word).length) (hR : LR.length = (rs.flatMap ws.word).length)
    (hT : T.LabelsTyped ws listOne tsrc (LU' ++ LQ) (dualLabels LP ++ LU))
    (hJ : J.LabelsTyped ws listOne tsrc LU (LP ++ LR)) :
    (rotPastE e₀ a a' us rs T J).LabelsTyped ws listOne tsrc LU' (LR ++ dualLabels LQ) := by
  have hdQ : (dualLabels LQ).length = (ws.word a).length := by rw [length_dualLabels, hQ, hlen]
  have hdP : (dualLabels LP).length = (ws.word a').length := by rw [length_dualLabels, hP, hlen]
  have l1 := (labelsTyped_idsE (listOne := listOne) (tsrc := tsrc) empty us hU').tensor
    (Expr.labelsTyped_cup ws listOne tsrc a' hQ)
  have l2 := hT.tensor (Expr.labelsTyped_identity ws listOne tsrc a hdQ)
  have l3 := (Expr.labelsTyped_identity ws listOne tsrc a' hdP).tensor
    (hJ.tensor (Expr.labelsTyped_identity ws listOne tsrc a hdQ))
  have l4 := (Expr.labelsTyped_cap ws listOne tsrc a hP).tensor
    ((labelsTyped_idsE (listOne := listOne) (tsrc := tsrc) empty rs hR).tensor
      (Expr.labelsTyped_identity ws listOne tsrc a hdQ))
  exact (((l1.cast (List.append_nil _) (List.append_assoc _ _ _).symm).comp l2).comp
    (l3.cast (List.append_assoc _ _ _).symm (by simp only [List.append_assoc]))).comp
    (l4.cast rfl (List.nil_append _))

/-- **A cap at a position of the output of a map carries the labels**: the cap of the word at `a'` closes its dual and
itself between the words at `ls` and at `rs`. -/
theorem labelsTyped_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : SymPlGH.Record.Direct.Expr}
    {S LL LQ LR : List LabelSeg} (empty : ws.word e₀ = []) (hQ : LQ.length = (ws.word a').length)
    (hL : LL.length = (ls.flatMap ws.word).length) (hR : LR.length = (rs.flatMap ws.word).length)
    (hJ : J.LabelsTyped ws listOne tsrc S (LL ++ ((dualLabels LQ ++ LQ) ++ LR))) :
    (capAtE e₀ a' ls rs J).LabelsTyped ws listOne tsrc S (LL ++ LR) :=
  hJ.comp (((labelsTyped_idsE (listOne := listOne) (tsrc := tsrc) empty ls hL).tensor
    ((Expr.labelsTyped_cap ws listOne tsrc a' hQ).tensor
      (labelsTyped_idsE (listOne := listOne) (tsrc := tsrc) empty rs hR))).cast rfl (by simp))

/-- **A state bent into a map carries the labels**: the input reads the duals of the labels of the bent word. -/
theorem labelsTyped_bendE {e₀ s₁ : ℕ} {is os : List ℕ} {β : SymPlGH.Record.Direct.Expr}
    {Sβ LS LO : List LabelSeg} (empty : ws.word e₀ = []) (hI : (dualLabels LS).length = (is.flatMap ws.word).length)
    (hS : LS.length = (ws.word s₁).length) (hO : LO.length = (os.flatMap ws.word).length)
    (hβ : β.LabelsTyped ws listOne tsrc Sβ (LS ++ LO)) :
    (bendE e₀ s₁ is os β).LabelsTyped ws listOne tsrc (dualLabels LS ++ Sβ) LO :=
  ((labelsTyped_idsE (listOne := listOne) (tsrc := tsrc) empty is hI).tensor hβ).comp
    (((Expr.labelsTyped_cap ws listOne tsrc s₁ hS).tensor
      (labelsTyped_idsE (listOne := listOne) (tsrc := tsrc) empty os hO)).cast (List.append_assoc _ _ _)
      (List.nil_append _))

/-- **The last input letter of a map bent to the end of its output carries the labels**: the output ends with the
duals of the labels of the bent letter. -/
theorem labelsTyped_bendInE {e₀ c d : ℕ} {us : List ℕ} {g : SymPlGH.Record.Direct.Expr}
    {LU Ly LV : List LabelSeg} (empty : ws.word e₀ = []) (hU : LU.length = (us.flatMap ws.word).length)
    (hy : Ly.length = (ws.word c).length) (hd : (dualLabels Ly).length = (ws.word d).length)
    (hg : g.LabelsTyped ws listOne tsrc (LU ++ Ly) LV) :
    (bendInE e₀ c d us g).LabelsTyped ws listOne tsrc LU (LV ++ dualLabels Ly) :=
  (((labelsTyped_idsE (listOne := listOne) (tsrc := tsrc) empty us hU).tensor
    (Expr.labelsTyped_cup ws listOne tsrc c hy)).cast (List.append_nil _) (List.append_assoc _ _ _).symm).comp
    (hg.tensor (Expr.labelsTyped_identity ws listOne tsrc d hd))

/-- **The first output letter of a map bent to the front of its input carries the labels**: the input starts with the
duals of the labels of the bent letter. -/
theorem labelsTyped_bendOutE {e₀ c d : ℕ} {vs : List ℕ} {f : SymPlGH.Record.Direct.Expr}
    {LU Ly LV : List LabelSeg} (empty : ws.word e₀ = []) (hV : LV.length = (vs.flatMap ws.word).length)
    (hy : Ly.length = (ws.word c).length) (hd : (dualLabels Ly).length = (ws.word d).length)
    (hf : f.LabelsTyped ws listOne tsrc LU (Ly ++ LV)) :
    (bendOutE e₀ c d vs f).LabelsTyped ws listOne tsrc (dualLabels Ly ++ LU) LV :=
  ((Expr.labelsTyped_identity ws listOne tsrc d hd).tensor hf).comp
    (((Expr.labelsTyped_cap ws listOne tsrc c hy).tensor
      (labelsTyped_idsE (listOne := listOne) (tsrc := tsrc) empty vs hV)).cast (List.append_assoc _ _ _)
      (List.nil_append _))

end Pieces

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {ws : WordProgram} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The bent transport carries the labels of the word it crosses** and any labels on its two currents: from the
current `(M', true)` and `X` to `X` and the current `(M, true)`. -/
theorem labelsTyped_tauE {e₀ x a b c m c' m' : ℕ} {LX : List LabelSeg} (d₁ d₂ : LabelSeg)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (empty : ws.word e₀ = []) (hx : LX.length = (ws.word x).length)
    (ha : (ws.word a).length = (ws.word x).length + 1) (hb : (ws.word b).length = (ws.word x).length + 1)
    (hc : (ws.word c).length = 1) (hm : (ws.word m).length = 1) (hc' : (ws.word c').length = 1)
    (hm' : (ws.word m').length = 1) :
    (T.tauE e₀ x a b c m c' m').LabelsTyped ws listOne tsrc (d₁ :: LX) (LX ++ [d₂]) := by
  have hco := Expr.labelsTyped_transport ws listOne tsrc T.transportLabel a b (LX := LX) (c := LabelSeg.dual d₂)
    (d := LabelSeg.dual d₁) htr (by simp [ha, hx]) (by simp [hb, hx])
  have hin := labelsTyped_bendInE (us := [x]) (c := c) (d := m) (Ly := [LabelSeg.dual d₂]) empty (by simp [hx])
    (by simp [hc]) (by simp [dualLabels, hm]) hco
  have hout := labelsTyped_bendOutE (vs := [x, m]) (c := c') (d := m') (Ly := [LabelSeg.dual d₁])
    (LV := LX ++ dualLabels [LabelSeg.dual d₂]) empty (by simp [hx, hm, dualLabels]) (by simp [hc'])
    (by simp [dualLabels, hm']) (hin.cast rfl (by simp))
  have dd : ∀ z : LabelSeg, LabelSeg.dual (LabelSeg.dual z) = z := fun z => by
    simpa [dualLabels] using dualLabels_dualLabels [z]
  refine hout.cast ?_ ?_
  · simp [dualLabels, dd]
  · simp [dualLabels, dd]

/-- **The splitting of a current carries any labels** when its adjoint product has no table source. -/
theorem labelsTyped_currentSplitE {e₀ c s₁ pw l r lab : ℕ} (d z₂ z₃ : LabelSeg)
    (free : listOne lab = true → ∀ n k j, tsrc lab n k j = none) (empty : ws.word e₀ = [])
    (hc : (ws.word c).length = 1) (hs : (ws.word s₁).length = 1) (hpw : (ws.word pw).length = 3)
    (hl : (ws.word l).length = 1) (hr : (ws.word r).length = 1) :
    (currentSplitE e₀ c s₁ pw l r lab).LabelsTyped ws listOne tsrc [d] [z₂, z₃] := by
  have hco := Expr.labelsTyped_coupon ws listOne tsrc lab e₀ pw (S := []) (P := [LabelSeg.dual d] ++ [z₂, z₃])
    (by simp [empty]) (by simp [hpw]) free
  have h := labelsTyped_bendE (is := [c]) (os := [l, r]) (s₁ := s₁) (LS := [LabelSeg.dual d]) (LO := [z₂, z₃])
    empty (by simp [dualLabels, hc]) (by simp [hs]) (by simp [hl, hr]) hco
  refine h.cast ?_ rfl
  simpa [dualLabels] using dualLabels_dualLabels [d]

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {cross : List ℕ} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The identity of the word of a factor carries any labels of its length.** -/
theorem labelsTyped_idOpt (fits : T.FuseFits X F ws cross) {s : Bool} {o : Option ℕ} (h : T.FactorOK s o)
    {L : List LabelSeg} (hL : L.length = (X.vacW o).length) : (X.idOpt F o).LabelsTyped ws listOne tsrc L L := by
  cases o with
  | none => exact Expr.labelsTyped_identity ws listOne tsrc F.e₀ (by rw [fits.empty]; simpa [vacW] using hL)
  | some ω =>
    exact Expr.labelsTyped_identity ws listOne tsrc _ (by rw [fits.letter s ω (h ω rfl) true]; simpa [vacW] using hL)

/-- **The vacuum of a factor carries any labels of the length of its word** when the vacua have no table source. -/
theorem labelsTyped_vexprE (fits : T.FuseFits X F ws cross) {s : Bool} {o : Option ℕ} (h : T.FactorOK s o)
    (hvac : ∀ ω ∈ T.vacua s, listOne ω = true → ∀ n k j, tsrc ω n k j = none) {L : List LabelSeg}
    (hL : L.length = (X.vacW o).length) : (X.vexprE F o).LabelsTyped ws listOne tsrc [] L := by
  cases o with
  | none =>
    have hL0 : L = [] := List.length_eq_zero_iff.mp (by simpa [vacW] using hL)
    subst hL0
    exact Expr.labelsTyped_identity ws listOne tsrc F.e₀ (by rw [fits.empty]; rfl)
  | some ω =>
    exact Expr.labelsTyped_coupon ws listOne tsrc ω F.e₀ _ (by rw [fits.empty]; rfl)
      (by rw [fits.letter s ω (h ω rfl) true]; simpa [vacW] using hL) (hvac ω (h ω rfl))

/-- **The transport of a factor across the word at `x` carries the labels of the word** and any labels on the
factors when the word is not empty; across the empty word the factor keeps its labels. -/
theorem labelsTyped_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    {LX L₁ L₂ : List LabelSeg} (hX : LX.length = (ws.word x).length)
    (h₁ : L₁.length = (X.vacW (X.crossF (ws.word x) o)).length) (h₂ : L₂.length = (X.vacW o).length)
    (hnil : ws.word x = [] → L₁ = L₂) :
    (X.tauOpt F ws x o).LabelsTyped ws listOne tsrc (L₁ ++ LX) (LX ++ L₂) := by
  obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
  cases o with
  | none =>
    have e₁ : L₁ = [] := List.length_eq_zero_iff.mp (by simpa [vacW, crossF] using h₁)
    have e₂ : L₂ = [] := List.length_eq_zero_iff.mp (by simpa [vacW] using h₂)
    subst e₁ e₂
    exact (Expr.labelsTyped_identity ws listOne tsrc x hX).cast (List.nil_append _).symm (List.append_nil _).symm
  | some ω =>
    have hω := h ω rfl
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      have eX : LX = [] := List.length_eq_zero_iff.mp (by rw [hX, hE]; rfl)
      obtain rfl := hnil hE
      subst eX
      refine (Expr.labelsTyped_identity ws listOne tsrc (L := L₁) _ ?_).cast (List.append_nil _).symm
        (List.nil_append _).symm
      rw [h₂, fits.letter s ω hω true]
      rfl
    rw [X.tauOpt_of_ne hE]
    rw [X.crossF_of_ne hE] at h₁
    obtain ⟨hω', lω'⟩ := X.transportMem s ω hω (ws.word x) oldX basedX
    have hm' : ∀ b, ws.word (F.letter (X.transported (ws.word x) (X.vacLetter ω)) b) =
        [(X.transported (ws.word x) (X.vacLetter ω),b)] := by
      intro b
      have := fits.letter s _ hω' b
      rwa [lω'] at this
    obtain ⟨d₁, rfl⟩ : ∃ d₁, L₁ = [d₁] := List.length_eq_one_iff.mp (by simpa [vacW] using h₁)
    obtain ⟨d₂, rfl⟩ : ∃ d₂, L₂ = [d₂] := List.length_eq_one_iff.mp (by simpa [vacW] using h₂)
    exact T.labelsTyped_tauE d₁ d₂ htr fits.empty hX (by rw [fits.transCut x hx s ω hω]; simp)
      (by rw [fits.transWord x hx s ω hω]; simp) (by rw [fits.letter s ω hω false]; rfl)
      (by rw [fits.letter s ω hω true]; rfl) (by rw [hm' false]; rfl) (by rw [hm' true]; rfl)

/-- **The transport of the two factors across the word at `x` carries the labels of the word** and any labels on the
factors when the word is not empty; across the empty word the factors keep their labels. -/
theorem labelsTyped_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {fb fa : Option ℕ}
    (hb : T.FactorOK true fb) (ha : T.FactorOK false fa)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    {LX Lb' La' Lb La : List LabelSeg} (hX : LX.length = (ws.word x).length)
    (hb' : Lb'.length = (X.vacW (X.crossF (ws.word x) fb)).length)
    (ha' : La'.length = (X.vacW (X.crossF (ws.word x) fa)).length)
    (hLb : Lb.length = (X.vacW fb).length) (hLa : La.length = (X.vacW fa).length)
    (hnilb : ws.word x = [] → Lb' = Lb) (hnila : ws.word x = [] → La' = La) :
    (X.pairTransE F ws x fb fa).LabelsTyped ws listOne tsrc (Lb' ++ (La' ++ LX)) ((LX ++ Lb) ++ La) := by
  obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
  have l1 := (X.labelsTyped_idOpt (listOne := listOne) (tsrc := tsrc) fits
    (X.factorOK_crossF hb oldX basedX) hb').tensor (X.labelsTyped_tauOpt fits hx ha htr hX ha' hLa hnila)
  have l2 := (X.labelsTyped_tauOpt fits hx hb htr hX hb' hLb hnilb).tensor
    (X.labelsTyped_idOpt (listOne := listOne) (tsrc := tsrc) fits ha hLa)
  exact l1.comp (l2.cast (List.append_assoc _ _ _) rfl)

/-- **The splitting of the joined factor carries any labels of the two factors**, from some labels of the joined one,
when the adjoint products have no table source. -/
theorem labelsTyped_vjoinE (fits : T.FuseFits X F ws cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s)
    {o : Option ℕ} (h : T.FactorOK s o)
    (hprod : ∀ ωL ∈ T.vacua s, ∀ ωR ∈ T.vacua s, listOne (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) = true →
      ∀ n k j, tsrc (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) n k j = none)
    {L : List LabelSeg} (hL : L.length = (X.vacW (some ω) ++ X.vacW o).length) :
    ∃ S : List LabelSeg, S.length = (X.vacW (X.vjoinF ω o)).length ∧
      (X.vjoinE F ω o).LabelsTyped ws listOne tsrc S L := by
  cases o with
  | none =>
    refine ⟨L, by simpa [vjoinF, vacW] using hL, ?_⟩
    exact X.labelsTyped_idOpt fits (s := s) (fun _ e => (Option.some.inj e) ▸ hω) (by simpa [vacW] using hL)
  | some ω₂ =>
    have h₂ := h ω₂ rfl
    obtain ⟨hC, lC⟩ := X.productMem s ω₂ h₂ ω hω
    have hc := fits.letter s _ hC true
    have hs := fits.letter s _ hC false
    rw [lC] at hc hs
    obtain ⟨z₂, z₃, rfl⟩ : ∃ z₂ z₃, L = [z₂, z₃] := List.length_eq_two.mp (by simpa [vacW] using hL)
    refine ⟨[z₂], by simp [vjoinF, vacW], ?_⟩
    exact ReplayTable.labelsTyped_currentSplitE z₂ z₂ z₃ (hprod ω hω ω₂ h₂) fits.empty (by rw [hc]; rfl)
      (by rw [hs]; rfl) (by rw [fits.prodWord s ω hω ω₂ h₂]; rfl) (by rw [fits.letter s ω hω true]; rfl)
      (by rw [fits.letter s ω₂ h₂ true]; rfl)

/-- **Prepending a factor carries any labels of the prepended factor and the two old ones**, from some labels of the
two new factors. -/
theorem labelsTyped_vprependE (fits : T.FuseFits X F ws cross) {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hprod : ∀ s', ∀ ωL ∈ T.vacua s', ∀ ωR ∈ T.vacua s',
      listOne (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) = true →
        ∀ n k j, tsrc (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) n k j = none)
    {L : List LabelSeg} (hL : L.length = (X.vacW o ++ (X.vacW fb ++ X.vacW fa)).length) :
    ∃ S : List LabelSeg,
      S.length = (X.vacW (X.vprependF F ws o s fb fa).1 ++ X.vacW (X.vprependF F ws o s fb fa).2).length ∧
        (X.vprependE F ws o s fb fa).LabelsTyped ws listOne tsrc S L := by
  cases o with
  | none =>
    have h0 : (X.vacW none).length = 0 := rfl
    have hL' : L.length = (X.vacW fb).length + (X.vacW fa).length := by
      rw [hL, List.length_append, List.length_append, h0]; omega
    refine ⟨L, ?_, ?_⟩
    · show L.length = (X.vacW fb ++ X.vacW fa).length
      rw [List.length_append]; exact hL'
    · have h := (X.labelsTyped_idOpt (listOne := listOne) (tsrc := tsrc) fits hb
        (L := L.take (X.vacW fb).length) (by rw [List.length_take]; omega)).tensor
        (X.labelsTyped_idOpt (listOne := listOne) (tsrc := tsrc) fits ha (L := L.drop (X.vacW fb).length)
          (by rw [List.length_drop]; omega))
      rw [List.take_append_drop] at h
      exact h
  | some ω =>
    have hω := ho ω rfl
    have h1 : (X.vacW (some ω)).length = 1 := rfl
    have hL' : L.length = 1 + (X.vacW fb).length + (X.vacW fa).length := by
      rw [hL, List.length_append, List.length_append, h1]; omega
    cases s with
    | true =>
      obtain ⟨S₁, hS₁, h₁⟩ := X.labelsTyped_vjoinE fits hω hb (hprod true) (L := L.take (1 + (X.vacW fb).length))
        (by rw [List.length_take, List.length_append, h1]; omega)
      refine ⟨S₁ ++ L.drop (1 + (X.vacW fb).length), ?_, ?_⟩
      · show (S₁ ++ L.drop (1 + (X.vacW fb).length)).length = (X.vacW (X.vjoinF ω fb) ++ X.vacW fa).length
        rw [List.length_append, List.length_append, hS₁, List.length_drop]; omega
      · have h := h₁.tensor (X.labelsTyped_idOpt (listOne := listOne) (tsrc := tsrc) fits ha
          (L := L.drop (1 + (X.vacW fb).length)) (by rw [List.length_drop]; omega))
        rw [List.take_append_drop] at h
        exact h
    | false =>
      have hxω := fits.crossLetter false ω hω
      have wω := fits.letter false ω hω true
      have hcb := X.factorOK_crossF hb (fits.crossOld _ hxω).1 (fits.crossOld _ hxω).2
      obtain ⟨S₂, hS₂, h₂⟩ := X.labelsTyped_vjoinE fits hω ha (hprod false)
        (L := L.take 1 ++ L.drop (1 + (X.vacW fb).length))
        (by rw [List.length_append, List.length_take, List.length_drop, List.length_append, h1]; omega)
      let Lcb : List LabelSeg :=
        List.replicate (X.vacW (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb)).length default
      have l1 := (X.labelsTyped_idOpt (listOne := listOne) (tsrc := tsrc) fits hcb (L := Lcb)
        (List.length_replicate ..)).tensor h₂
      have l2 := (X.labelsTyped_tauOpt fits hxω hb htr (LX := L.take 1) (L₁ := Lcb)
        (L₂ := (L.drop 1).take (X.vacW fb).length) (by rw [wω, List.length_take, List.length_singleton]; omega)
        (List.length_replicate ..) (by rw [List.length_take, List.length_drop]; omega)
        (fun e => absurd (wω.symm.trans e) (List.cons_ne_nil _ _))).tensor
        (X.labelsTyped_idOpt (listOne := listOne) (tsrc := tsrc) fits ha (L := L.drop (1 + (X.vacW fb).length))
          (by rw [List.length_drop]; omega))
      refine ⟨Lcb ++ S₂, ?_, ?_⟩
      · show (Lcb ++ S₂).length =
          (X.vacW (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb) ++ X.vacW (X.vjoinF ω fa)).length
        rw [List.length_append, List.length_append, hS₂, List.length_replicate]
      · have e : L.drop (1 + (X.vacW fb).length) = (L.drop 1).drop (X.vacW fb).length := by
          rw [List.drop_drop]
        refine l1.comp (l2.cast (by simp only [List.append_assoc]) ?_)
        rw [List.append_assoc, e, List.take_append_drop, List.take_append_drop]

/-- **The normalization of a list of factors carries any labels of the factors**, from some labels of the two
factors of the normal form. -/
theorem labelsTyped_vnormE (fits : T.FuseFits X F ws cross)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hprod : ∀ s', ∀ ωL ∈ T.vacua s', ∀ ωR ∈ T.vacua s',
      listOne (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) = true →
        ∀ n k j, tsrc (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) n k j = none) :
    ∀ fs : List (Option ℕ × Bool), FactorsOK T fs → ∀ {L : List LabelSeg},
      L.length = (X.vlistW (fs.map Prod.fst)).length →
      ∃ S : List LabelSeg, S.length = (X.vacW (X.vnormF F ws fs).1 ++ X.vacW (X.vnormF F ws fs).2).length ∧
        (X.vnormE F ws fs).LabelsTyped ws listOne tsrc S L
  | [], _, L, hL => by
    have hL0 : L = [] := List.length_eq_zero_iff.mp (by simpa [vlistW] using hL)
    subst hL0
    exact ⟨[], by simp [vnormF, vacW], Expr.labelsTyped_identity ws listOne tsrc F.e₀ (by rw [fits.empty]; rfl)⟩
  | (o,s) :: fs, h, L, hL => by
    have ho : T.FactorOK s o := h (o,s) List.mem_cons_self
    have hfs : FactorsOK T fs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits fs hfs
    have hL' : L.length = (X.vacW o).length + (X.vlistW (fs.map Prod.fst)).length := by
      rw [hL]; simp only [vlistW, List.map_cons, List.flatMap_cons, List.length_append]
    obtain ⟨S', hS', h'⟩ := labelsTyped_vnormE fits htr hprod fs hfs (L := L.drop (X.vacW o).length)
      (by rw [List.length_drop]; omega)
    have l2 := (X.labelsTyped_idOpt (listOne := listOne) (tsrc := tsrc) fits ho (L := L.take (X.vacW o).length)
      (by rw [List.length_take]; omega)).tensor h'
    obtain ⟨S, hS, l1⟩ := X.labelsTyped_vprependE fits ho hb ha htr hprod
      (L := L.take (X.vacW o).length ++ S')
      (by simp only [List.length_append, List.length_take, hS']; omega)
    refine ⟨S, hS, ?_⟩
    have l := l1.comp l2
    rw [List.take_append_drop] at l
    exact l

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
