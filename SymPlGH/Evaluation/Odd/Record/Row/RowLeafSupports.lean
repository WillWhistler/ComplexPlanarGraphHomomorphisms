module

public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafLabels
public import SymPlGH.Evaluation.Odd.Record.Row.RowFields

/-!
# The supports of the leaves of kind F read through the table of their legs

Lemma 12.9 (at a node of kind F the support `R_(v,gamma)` is the union, over the readings `l` at its
bounded local legs and occurrences that the table sends to a nonzero row, of `{local readings = l}`).

The legs of a node (`legValue`) are decoded back into the codes of its variables (`decodeYs`, `decodeYs_legs`) and the
selected letters of its input selection (`decodeTu`, `decodeTu_legs`), when there are at most `By` variables and the
input has at most `Kd` letters fitting after them. So the support of a leaf without word nodes at a reached column is,
on the domain, the table of its row (`leafSb`) at its legs (`RowVisit.suppAt_leaf_iff`): its row is read at its codes,
the empty turn tuple and its input selection. Its output classes are the table of its output (`leafOb`) at its legs
(`RowVisit.outCls_leaf_iff`), when its output selection is the output at its only consistent labelling agreeing with its
codes.

The two tables of a leaf depend on its expression and its right lift only, not on the word program of the text, when
the expansion and the word coordinates of the leaf do not (a leaf without word nodes): the table of the row is read at
any word program with the same expansion and word coordinates (`leafSb_congr`). So the block of the leaf is the
template of these tables (`leafTmplF`) read at the empty word program, placed at the first fibre of its legs
(`placeTemplate_leafTmplF`), a fixed table on the expressions and the right lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion)

/-! ## Decoding the legs -/

section Decode

variable {n d rV : ℕ} {readers : Fin n → ℕ} (hd : d ≤ rV) (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ rV)

/-- The code of a variable read off a leg. -/
def decodeCode (x : Fin rV) : Option (Fin d) := if h : (x : ℕ) < d then some ⟨x, h⟩ else none

/-- The selected letter read off a leg. -/
def decodeSlot (x : Fin rV) : Option (Σ a : Fin n, Fin (readers a)) :=
  if h : (x : ℕ) < ∑ a, readers a then some (finSigmaFinEquiv.symm ⟨x, h⟩) else none

/-- **The codes of the variables read off the first `nV` legs.** -/
def decodeYs (nV : ℕ) (a : List (Fin rV)) : List (Fin d) := (a.take nV).filterMap decodeCode

/-- **The selected letters read off the `m` legs after the first `By`.** -/
def decodeTu (By m : ℕ) (a : List (Fin rV)) : TSel readers := ((a.drop By).take m).filterMap decodeSlot

/-- Decoding the code of `y` gives `y`. -/
theorem decodeCode_castLE (y : Fin d) : decodeCode (rV := rV) (Fin.castLE hd y) = some y := by
  simp [decodeCode, y.isLt]

/-- Decoding the slot leg code of a slot gives the slot. -/
theorem decodeSlot_slotLegCode (s : Σ a : Fin n, Fin (readers a)) :
    decodeSlot (rV := rV) (slotLegCode hs s) = some s := by
  have hv : ((slotLegCode hs s : Fin rV) : ℕ) = (finSigmaFinEquiv s : ℕ) := rfl
  unfold decodeSlot
  rw [dite_eq_left (by rw [hv]; exact (finSigmaFinEquiv s).isLt)]
  congr 1
  rw [Equiv.symm_apply_eq]
  exact Fin.ext hv

/-- **The codes of the variables are read off the legs** when there are at most `By` of them. -/
theorem decodeYs_legs (B By Kd : ℕ) (dfl : Fin rV) (ys : List (Fin d)) (tu : TSel readers) (hy : ys.length ≤ By)
    (hB : By ≤ B) :
    decodeYs ys.length (List.ofFn fun j : Fin B => legValue By rV hd hs dfl ys (tu.take Kd) j) = ys := by
  have ht : (List.ofFn fun j : Fin B => legValue By rV hd hs dfl ys (tu.take Kd) j).take ys.length =
      ys.map (Fin.castLE hd) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn, List.length_map]
      omega
    · intro i h₁ h₂
      simp only [List.length_map] at h₂
      have hiB : i < By := by omega
      simp only [List.getElem_take, List.getElem_ofFn, legValue, List.getElem_map, hiB, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simpa using h₂), List.getElem_map]
  have hf : (decodeCode (rV := rV) ∘ Fin.castLE hd) = some := funext (decodeCode_castLE hd)
  unfold decodeYs
  rw [ht, List.filterMap_map, hf, List.filterMap_some]

/-- **The selected letters of the input are read off the legs** when they fit after the first `By` legs and there are
at most `Kd` of them. -/
theorem decodeTu_legs (B By Kd : ℕ) (dfl : Fin rV) (ys : List (Fin d)) (tu : TSel readers)
    (hKd : tu.length ≤ Kd) (hB : By + tu.length ≤ B) :
    decodeTu By tu.length (List.ofFn fun j : Fin B => legValue By rV hd hs dfl ys (tu.take Kd) j) = tu := by
  have ht : ((List.ofFn fun j : Fin B => legValue By rV hd hs dfl ys (tu.take Kd) j).drop By).take tu.length =
      tu.map (slotLegCode hs) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn, List.length_map]
      omega
    · intro i h₁ h₂
      simp only [List.length_map] at h₂
      have hiB : ¬ By + i < By := by omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, legValue, List.getElem_map, hiB,
        ↓reduceIte]
      rw [Nat.add_sub_cancel_left, List.take_of_length_le hKd, List.getD_eq_getElem _ _ (by simpa using h₂),
        List.getElem_map]
  have hf : (decodeSlot (rV := rV) ∘ slotLegCode hs) = some :=
    funext (decodeSlot_slotLegCode hs)
  unfold decodeTu
  rw [ht, List.filterMap_map, hf, List.filterMap_some]

end Decode

/-! ## The supports of the leaves -/

section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)
  (Asel : SelAlg R) {Z : Type} (O : Z → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : Z → LiftSelAlg n readers R.Perms H mv) (D : Z → Prop)
  {rV : ℕ} (hd : d ≤ rV) (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ rV) (By : ℕ)

open Classical in
/-- **The table of the support of a leaf** at a right lift and a column (Lemma 12.9 at a node of kind F): the column is
reached and the row of the leaf at the codes and the selected letters read off the legs, with no turns, is nonzero
there. -/
def leafSb (ρ : H) (c : CExpr S) (nV m : ℕ) (a : List (Fin rV)) (col : Fin M.blocks) : Bool :=
  decide (T.Reached M ρ col ∧ rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ c
    (decodeYs (d := d) nV a) [] (decodeTu (readers := readers) By m a) col)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d)

/-- **The support of a leaf without word nodes at a reached column is the table of its row at its legs** (Lemma 12.9 at
a node of kind F): when the turns of the oracle at the leaf are empty, its codes are at most `By` and its input
selection has at most `Kd` letters fitting after them, on the domain. -/
theorem suppAt_leaf_iff (B Kd : ℕ) (dfl : Fin rV) (hnil : ∀ z, oracleTurns hr Asel (O z) v.node v.off = [])
    (hy : ∀ z, D z → (v.y z).length ≤ By) (hB : By ≤ B) (nV m : ℕ) (hnV : ∀ z, D z → (v.y z).length = nV)
    (hm : ∀ z, D z → ((AL z).den (v.σ z)).length = m) (hKd : m ≤ Kd) (hBm : By + m ≤ B)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      D z ∧ leafSb W T readers hreaders mat A act couponOutL hsize code hrL X ws wp By v.ρ v.node nV m
        (List.ofFn fun j : Fin B => legValue By rV hd hs dfl (v.y z) (((AL z).den (v.σ z)).take Kd) j) col = true := by
  unfold suppAt RowVisit.supp leafSb
  rw [hnil z]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hreach, hz, hrow⟩
    refine ⟨hz, hreach, ?_⟩
    rw [← hnV z hz, ← hm z hz, decodeYs_legs hd hs B By Kd dfl _ _ (hy z hz) hB,
      decodeTu_legs hd hs B By Kd dfl _ _ (by rw [hm z hz]; exact hKd) (by rw [hm z hz]; exact hBm)]
    exact hrow
  · rintro ⟨hz, hreach, hrow⟩
    refine ⟨hreach, hz, ?_⟩
    rw [← hnV z hz, ← hm z hz, decodeYs_legs hd hs B By Kd dfl _ _ (hy z hz) hB,
      decodeTu_legs hd hs B By Kd dfl _ _ (by rw [hm z hz]; exact hKd) (by rw [hm z hz]; exact hBm)] at hrow
    exact hrow

end RowVisit

end Leaves

/-! ## The output classes of the leaves -/

section Outputs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ} {H : Type}
  [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) {d : ℕ} (code : R.Perms ↪ Fin d)
  (hrL : ∀ a, readers a ≤ d) (inProgram outP : CExpr S → H) (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (AL : Z → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel) (VC : WordClasses T M)
  (D : Z → Prop) {rV : ℕ} (hd : d ≤ rV) (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ rV) (By : ℕ)

open Classical in
/-- **The table of the output classes of a leaf** at a right lift, a column and a class (Lemma 12.9 at a node of kind
F): the column is reached and, at the consistent labellings of its expansion agreeing with the codes read off the legs,
the left block of the column under the selected output word, from the selected letters read off the legs, has the
class. -/
def leafOb (ρ : H) (c : CExpr S) (E : Σ u v, Expr S u v) (ps : List ℕ) (nV m : ℕ) (a : List (Fin rV))
    (col : Fin M.blocks) (K : Fin VC.classes) : Bool :=
  decide (T.Reached M ρ col ∧ ∃ ℓ : Expr.Labels R.Perms readers E.2.2,
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ ∧
      Agrees code hrL E.2.2 ℓ ps (decodeYs (d := d) nV a) ∧
      (M.leftOf (T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
        (decodeTu (readers := readers) By m a)) (permLift (outP c) ρ)) col).bind
          (VC.classOf (permLift (outP c) ρ)) = some K)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d)

/-- **The output classes of a leaf at a reached column are the table of its output at its legs** (Lemma 14.36):
on the domain, when the output selection of the leaf is the output at a consistent labelling agreeing with its
codes, which is the only one, of its input selection, its codes are at most `By` and its input selection has at most
`Kd` letters fitting after them. -/
theorem outCls_leaf_iff (B Kd : ℕ) (dfl : Fin rV) (E : Σ u v, Expr S u v) (ps : List ℕ)
    (ℓ : Z → Expr.Labels R.Perms readers E.2.2)
    (hcons : ∀ z, D z → R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ E.2.2 (ℓ z) ∧
      Agrees code hrL E.2.2 (ℓ z) ps (v.y z))
    (huniq : ∀ z, D z → ∀ ℓ' : Expr.Labels R.Perms readers E.2.2,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ E.2.2 ℓ' →
        Agrees code hrL E.2.2 ℓ' ps (v.y z) → ℓ' = ℓ z)
    (hout : ∀ z, D z → v.outSel readers code act inProgram outP ws AL HoutL z =
      T.outSelL readers hreaders couponOutL v.ρ E.2.2 (ℓ z) ((AL z).den (v.σ z)))
    (hy : ∀ z, D z → (v.y z).length ≤ By) (hB : By ≤ B) (nV m : ℕ) (hnV : ∀ z, D z → (v.y z).length = nV)
    (hm : ∀ z, D z → ((AL z).den (v.σ z)).length = m) (hKd : m ≤ Kd) (hBm : By + m ≤ B)
    (col : Fin M.blocks) (K : Fin VC.classes) (z : Z) :
    v.outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K z ↔
      D z ∧ leafOb T readers hreaders mat A act couponOutL code hrL outP VC By v.ρ v.node E ps nV m
        (List.ofFn fun j : Fin B => legValue By rV hd hs dfl (v.y z) (((AL z).den (v.σ z)).take Kd) j) col K =
          true := by
  unfold outCls leafOb
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hz, hreach, hcls⟩
    refine ⟨hz, hreach, ℓ z, (hcons z hz).1, ?_, ?_⟩
    · rw [← hnV z hz, decodeYs_legs hd hs B By Kd dfl _ _ (hy z hz) hB]
      exact (hcons z hz).2
    · rw [← hm z hz, decodeTu_legs hd hs B By Kd dfl _ _ (by rw [hm z hz]; exact hKd) (by rw [hm z hz]; exact hBm),
        ← hout z hz]
      exact hcls
  · rintro ⟨hz, hreach, ℓ', hc, hag, hcls⟩
    rw [← hnV z hz, decodeYs_legs hd hs B By Kd dfl _ _ (hy z hz) hB] at hag
    rw [← hm z hz, decodeTu_legs hd hs B By Kd dfl _ _ (by rw [hm z hz]; exact hKd) (by rw [hm z hz]; exact hBm),
      huniq z hz ℓ' hc hag, ← hout z hz] at hcls
    exact ⟨hz, hreach, hcls⟩

end RowVisit

end Outputs

/-! ## The templates of the leaves -/

section Templates

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion S) (VC : WordClasses T M)
  {rV : ℕ} (By : ℕ)

/-- **The table of the row of a leaf is read at any word program with its expansion and its word coordinates.** -/
theorem leafSb_congr {ws ws' : SymPlGH.Record.Direct.WordProgram} {wp wp' : CExpr S → List ℕ} (ρ : H) (c : CExpr S)
    (nV m : ℕ) (a : List (Fin rV)) (col : Fin M.blocks)
    (hx : CExpr.expandVars X ws c = CExpr.expandVars X ws' c) (hw : wordCoords ws X wp c = wordCoords ws' X wp' c) :
    leafSb W T readers hreaders mat A act couponOutL hsize code hrL X ws wp By ρ c nV m a col =
      leafSb W T readers hreaders mat A act couponOutL hsize code hrL X ws' wp' By ρ c nV m a col := by
  unfold leafSb
  exact decide_eq_decide.mpr (and_congr_right fun _ => by unfold rowNZ; rw [hx, hw])

/-- **The template of the block of a leaf of kind F** (Lemma 12.9 at a node of kind F) at a right lift, with `B` legs
valued in `V`: the tables of its row and of its output (`leafSb`, `leafOb`) at the empty word program, its output word
read off its expansion. -/
def leafTmplF (ρ : H) (c : CExpr S) (V : List (Fin rV)) (B : ℕ) : List (List (List (Bool × ℕ))) :=
  leafTmpl M.blocks VC.classes V B
    (fun a col => leafSb W T readers hreaders mat A act couponOutL hsize code hrL X [] (fun _ => []) By ρ c (nVars c)
      (inLen [] c) a col)
    (fun a col K => match CExpr.expandVars X [] c with
      | some (E, qs) => leafOb T readers hreaders mat A act couponOutL code hrL (fun _ => wordPerm T.σ E.2.1) VC By ρ
          c E qs (nVars c) (inLen [] c) a col K
      | none => false)

/-- **The template of a leaf placed at the first fibre of its legs is its block** (Lemma 12.9 at a node of kind F):
read through the tables of its row and of its output at the word program of the text, when the expansion, the word
coordinates and the length of the input of the leaf do not depend on the word program and the output permutation of the
leaf is that of its output word. -/
theorem placeTemplate_leafTmplF {r₀ : ℕ} {ws : SymPlGH.Record.Direct.WordProgram} {wp : CExpr S → List ℕ}
    {outP : CExpr S → H} (ρ : H) (c : CExpr S) (V : List (Fin rV)) (B : ℕ) {E : Σ u v, Expr S u v} {qs : List ℕ}
    (hx : CExpr.expandVars X [] c = CExpr.expandVars X ws c) (hE : CExpr.expandVars X ws c = some (E, qs))
    (hw : wordCoords [] X (fun _ => []) c = wordCoords ws X wp c) (hl : inLen [] c = inLen ws c)
    (houtP : outP c = wordPerm T.σ E.2.1) (fib₀ b : ℕ) :
    EvenProg.placeTemplate (r₀ := r₀) fib₀ b
        (leafTmplF W T readers hreaders mat A act couponOutL hsize code hrL X VC By ρ c V B) =
      readBlock M.blocks VC.classes (List.sections (List.replicate B V)) (leafPiece fib₀ V)
        (fun a col => leafSb W T readers hreaders mat A act couponOutL hsize code hrL X ws wp By ρ c (nVars c)
          (inLen ws c) a col)
        (fun a col K => leafOb T readers hreaders mat A act couponOutL code hrL outP VC By ρ c E qs (nVars c)
          (inLen ws c) a col K) := by
  unfold leafTmplF
  rw [placeTemplate_leafTmpl, hx, hE, hl]
  congr 1
  · funext a col
    exact leafSb_congr W T readers hreaders mat A act couponOutL hsize code hrL X By ρ c _ _ a col hx hw
  · funext a col K
    simp only [leafOb]
    rw [houtP]

end Templates

end SymPlGH.Evaluation.Odd.Record
