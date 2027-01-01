module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsPlaces

/-!
# The refined fused datum: the reader pieces of the head cuts as the readers of the fused letters

See Section 15.

At the fused datum of charged data with readers `Θ_i` of the fused letters (`ResolvedChargedData.ExtendedReaders`) and
head cuts `E_c` of the pair words (`ExtendedReaders.HeadCuts`), the pieces `(i, c)` with matrices `E_c Θ_i` are read
on tuples of slots when the cuts are (`HeadCuts.Legs`: each cut is a tuple of slots of a list of sorts, injectively,
and the action on the cuts is the coordinatewise action of the slot permutations). The pieces are then the readers of
a reader system (`HeadCuts.pieceSys`): read on the slot `i` of the sort of the letter and on the legs of the cut,
permuted by the product action `(i, c) ↦ (g i, g c)`. The fused datum with these readers
(`HeadCuts.refinedInputs`) has the reader clauses of the fused letters (`HeadCuts.refinedLaws`): the pieces commute
with the left multiplications and the right action, are self-adjoint, orthogonal, sum to one and are moved by the slot
action along the product action. It has the reference, letters, passages, cups, caps and coupons of the fused datum of
the readers `Θ_i`; its readers over a slot sum to the reader of the slot (`HeadCuts.refined_fibre`).

At the head cuts of two old codes (`HeadCuts.ofPlaces`) the cut `(i_L, i_R)` is read on the slots `i_L`, `i_R` of the
sorts `s_L`, `s_R` (`HeadCuts.placesLegs`), so that the pieces are read on the triples `(i, i_L, i_R)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

namespace ReaderSystem

section AppendLegs

variable {σ : Type} {slots : σ → ℕ} {l1 l2 : List σ}

/-- An entry of `l1 ++ l2` before the length of `l1` is the entry of `l1`. -/
theorem get_append_lt (t : Fin (l1 ++ l2).length) (h : t.1 < l1.length) : (l1 ++ l2).get t = l1.get ⟨t.1, h⟩ := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  exact List.getElem_append_left h

/-- An index of `l1 ++ l2` not before the length of `l1` gives an index of `l2` after subtracting that length. -/
theorem lt_of_not_lt_append (t : Fin (l1 ++ l2).length) (h : ¬ t.1 < l1.length) : t.1 - l1.length < l2.length := by
  have h2 : t.1 < l1.length + l2.length := lt_of_lt_of_eq t.2 List.length_append
  omega

/-- An entry of `l1 ++ l2` not before the length of `l1` is the entry of `l2` at the shifted index. -/
theorem get_append_ge (t : Fin (l1 ++ l2).length) (h : ¬ t.1 < l1.length) :
    (l1 ++ l2).get t = l2.get ⟨t.1 - l1.length, lt_of_not_lt_append t h⟩ := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  exact List.getElem_append_right (Nat.le_of_not_lt h)

/-- The position of a leg of the first list in the concatenation. -/
def leftIdx (t : Fin l1.length) : Fin (l1 ++ l2).length := ⟨t.1, by rw [List.length_append]; omega⟩

/-- The position of a leg of the second list in the concatenation. -/
def rightIdx (t : Fin l2.length) : Fin (l1 ++ l2).length := ⟨l1.length + t.1, by rw [List.length_append]; omega⟩

/-- **The legs of a concatenation of two lists of sorts**: those of the first, then those of the second. -/
def appendLegs (a : (t : Fin l1.length) → Fin (slots (l1.get t))) (b : (t : Fin l2.length) → Fin (slots (l2.get t)))
    (t : Fin (l1 ++ l2).length) : Fin (slots ((l1 ++ l2).get t)) :=
  if h : t.1 < l1.length then Fin.cast (congrArg slots (get_append_lt t h).symm) (a ⟨t.1, h⟩)
  else Fin.cast (congrArg slots (get_append_ge t h).symm) (b ⟨t.1 - l1.length, lt_of_not_lt_append t h⟩)

/-- The appended legs at an index of the first list are the legs of the first list. -/
theorem appendLegs_val_lt (a : (t : Fin l1.length) → Fin (slots (l1.get t)))
    (b : (t : Fin l2.length) → Fin (slots (l2.get t))) (t : Fin (l1 ++ l2).length) (h : t.1 < l1.length) :
    (appendLegs a b t).val = (a ⟨t.1, h⟩).val := by
  simp [appendLegs, h]

/-- The appended legs at an index of the second list are the legs of the second list at the shifted index. -/
theorem appendLegs_val_ge (a : (t : Fin l1.length) → Fin (slots (l1.get t)))
    (b : (t : Fin l2.length) → Fin (slots (l2.get t))) (t : Fin (l1 ++ l2).length) (h : ¬ t.1 < l1.length) :
    (appendLegs a b t).val = (b ⟨t.1 - l1.length, lt_of_not_lt_append t h⟩).val := by
  simp [appendLegs, h]

/-- Appended legs determine the two families of legs. -/
theorem appendLegs_injective {a a' : (t : Fin l1.length) → Fin (slots (l1.get t))}
    {b b' : (t : Fin l2.length) → Fin (slots (l2.get t))} (h : appendLegs a b = appendLegs a' b') :
    a = a' ∧ b = b' := by
  constructor
  · funext t
    apply Fin.ext
    have e := congrArg Fin.val (congrFun h (leftIdx (l2 := l2) t))
    rw [appendLegs_val_lt _ _ _ t.2, appendLegs_val_lt _ _ _ t.2] at e
    exact e
  · funext t
    apply Fin.ext
    have hge : ¬ (rightIdx (l1 := l1) t).1 < l1.length := by simp [rightIdx]
    have e := congrArg Fin.val (congrFun h (rightIdx (l1 := l1) t))
    rw [appendLegs_val_ge _ _ _ hge, appendLegs_val_ge _ _ _ hge] at e
    have ht : (⟨(rightIdx (l1 := l1) t).1 - l1.length, lt_of_not_lt_append _ hge⟩ : Fin l2.length) = t :=
      Fin.ext (by simp [rightIdx])
    rw [ht] at e
    exact e

/-- The entry of `l1 ++ l2` at the shifted index of an index of `l2` is the entry of `l2`. -/
theorem get_rightIdx (t : Fin l2.length) : (l1 ++ l2).get (rightIdx t) = l2.get t := by
  have hge : ¬ (rightIdx (l1 := l1) t).1 < l1.length := by simp [rightIdx]
  rw [get_append_ge _ hge]
  congr 1
  exact Fin.ext (by simp [rightIdx])

/-- Every family of legs on `l1 ++ l2` is appended from legs on `l1` and on `l2`. -/
theorem appendLegs_surjective (l : (t : Fin (l1 ++ l2).length) → Fin (slots ((l1 ++ l2).get t))) :
    ∃ a b, appendLegs a b = l := by
  refine ⟨fun t => Fin.cast (congrArg slots (get_append_lt (leftIdx t) t.2)) (l (leftIdx t)),
    fun t => Fin.cast (congrArg slots (get_rightIdx t)) (l (rightIdx t)), funext fun t => Fin.ext ?_⟩
  by_cases h : t.1 < l1.length
  · rw [appendLegs_val_lt _ _ _ h]
    simp only [Fin.val_cast]
    exact congrArg (fun x => (l x).val) (Fin.ext rfl : leftIdx (l2 := l2) ⟨t.1, h⟩ = t)
  · rw [appendLegs_val_ge _ _ _ h]
    simp only [Fin.val_cast]
    exact congrArg (fun x => (l x).val)
      (Fin.ext (by simp [rightIdx]; omega) : rightIdx (l1 := l1) ⟨t.1 - l1.length, lt_of_not_lt_append t h⟩ = t)

/-- A slot permutation commutes with casting the slots along an equality of sorts. -/
theorem cast_slotPerm [Fintype σ] [DecidableEq σ] {s s' : σ} (e : s = s') (g : SlotPerm slots)
    (x : Fin (slots s)) : g s' (Fin.cast (congrArg slots e) x) = Fin.cast (congrArg slots e) (g s x) := by
  subst e
  rfl

/-- Moving the two families of legs by a slot permutation moves the appended legs. -/
theorem appendLegs_act [Fintype σ] [DecidableEq σ] (g : SlotPerm slots)
    (a a' : (t : Fin l1.length) → Fin (slots (l1.get t))) (b b' : (t : Fin l2.length) → Fin (slots (l2.get t)))
    (ha : ∀ t, a' t = g (l1.get t) (a t)) (hb : ∀ t, b' t = g (l2.get t) (b t)) (t : Fin (l1 ++ l2).length) :
    appendLegs a' b' t = g ((l1 ++ l2).get t) (appendLegs a b t) := by
  unfold appendLegs
  split_ifs with h
  · rw [ha]
    exact (cast_slotPerm (get_append_lt t h).symm g _).symm
  · rw [hb]
    exact (cast_slotPerm (get_append_ge t h).symm g _).symm

end AppendLegs

end ReaderSystem

namespace ResolvedChargedData

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd}

namespace ExtendedReaders

variable {E : X.ExtendedReaders}

namespace HeadCuts

variable (H : E.HeadCuts)

/-- **The legs of the head cuts** (Lemma 15.17): each cut of a fused letter is a tuple of slots of a list of sorts,
bijectively, the action of the slot permutations on the cuts is the coordinatewise action, and the sorts of the legs
of the readers and of the cuts are distinct. -/
structure Legs where
  /-- The sorts of the legs of the cuts of a fused letter. -/
  w : Fin 2 → List X.base.sorts
  /-- The slots of a cut. -/
  legs : ∀ j, H.Cut j → (t : Fin (w j).length) → Fin (X.base.slots ((w j).get t))
  legs_injective : ∀ j, Function.Injective (legs j)
  legs_surjective : ∀ j, Function.Surjective (legs j)
  legs_act : ∀ (g : X.base.Perms) j c t, legs j (H.cutAct g j c) t = g ((w j).get t) (legs j c t)
  /-- The sorts of the legs of the readers and of the cuts are distinct. -/
  nodup : ∀ j, ((E.rs j).w ++ w j).Nodup

/-- The numbering of the pieces `(i, c)` of a fused letter. -/
abbrev pieceEquiv (j : Fin 2) :
    Fin (Fintype.card (Fin (E.rs j).n × H.Cut j)) ≃ Fin (E.rs j).n × H.Cut j :=
  (Fintype.equivFin _).symm

/-- The product action of a slot permutation on the pieces, as a permutation. -/
def piecePerm (g : X.base.Perms) (j : Fin 2) : Equiv.Perm (Fin (E.rs j).n × H.Cut j) where
  toFun := H.pieceAct g j
  invFun := H.pieceAct g⁻¹ j
  left_inv p := by rw [← H.pieceAct_mul, inv_mul_cancel, H.pieceAct_one]
  right_inv p := by rw [← H.pieceAct_mul, mul_inv_cancel, H.pieceAct_one]

/-- **The product action on the numbered pieces.** -/
def pieceActHom (j : Fin 2) : X.base.Perms →* Equiv.Perm (Fin (Fintype.card (Fin (E.rs j).n × H.Cut j))) where
  toFun g := (H.pieceEquiv j).symm.permCongr (H.piecePerm g j)
  map_one' := Equiv.ext fun i => by
    show (H.pieceEquiv j).symm (H.pieceAct 1 j (H.pieceEquiv j i)) = i
    rw [H.pieceAct_one, Equiv.symm_apply_apply]
  map_mul' g h := Equiv.ext fun i => by
    show (H.pieceEquiv j).symm (H.pieceAct (g * h) j (H.pieceEquiv j i)) =
      (H.pieceEquiv j).symm
        (H.pieceAct g j (H.pieceEquiv j ((H.pieceEquiv j).symm (H.pieceAct h j (H.pieceEquiv j i)))))
    rw [H.pieceAct_mul, Equiv.apply_symm_apply]

/-- The numbering of the reader pieces carries the action by homomorphism to the action on the pieces. -/
theorem pieceEquiv_pieceActHom (g : X.base.Perms) (j : Fin 2) (i : Fin (Fintype.card (Fin (E.rs j).n × H.Cut j))) :
    H.pieceEquiv j (H.pieceActHom j g i) = H.pieceAct g j (H.pieceEquiv j i) := by
  show H.pieceEquiv j ((H.pieceEquiv j).symm (H.pieceAct g j (H.pieceEquiv j i))) = _
  rw [Equiv.apply_symm_apply]

variable {H}

/-- The slots of the numbered piece `(i, c)`: the legs of the reader `i`, then the legs of the cut `c`. -/
def pieceLegs (HL : H.Legs) (j : Fin 2) (i : Fin (Fintype.card (Fin (E.rs j).n × H.Cut j))) :
    (t : Fin ((E.rs j).w ++ HL.w j).length) → Fin (X.base.slots (((E.rs j).w ++ HL.w j).get t)) :=
  ReaderSystem.appendLegs ((E.rs j).legs (H.pieceEquiv j i).1) (HL.legs j (H.pieceEquiv j i).2)

/-- The legs of the reader pieces are distinct. -/
theorem pieceLegs_injective (HL : H.Legs) (j : Fin 2) : Function.Injective (pieceLegs HL j) := by
  intro i i' h
  obtain ⟨h1, h2⟩ := ReaderSystem.appendLegs_injective h
  exact (H.pieceEquiv j).injective (Prod.ext ((E.rs j).legs_injective h1) (HL.legs_injective j h2))

/-- Every family of legs is the legs of a reader piece. -/
theorem pieceLegs_surjective (HL : H.Legs) (j : Fin 2) : Function.Surjective (pieceLegs HL j) := by
  intro l
  obtain ⟨a, b, rfl⟩ := ReaderSystem.appendLegs_surjective l
  obtain ⟨i, rfl⟩ := (E.rs j).legs_surjective a
  obtain ⟨c, rfl⟩ := HL.legs_surjective j b
  refine ⟨(H.pieceEquiv j).symm (i, c), ?_⟩
  simp only [pieceLegs, Equiv.apply_symm_apply]

/-- The legs of a moved reader piece are the moved legs. -/
theorem pieceLegs_act (HL : H.Legs) (g : X.base.Perms) (j : Fin 2)
    (i : Fin (Fintype.card (Fin (E.rs j).n × H.Cut j))) (t : Fin ((E.rs j).w ++ HL.w j).length) :
    pieceLegs HL j (H.pieceActHom j g i) t = g (((E.rs j).w ++ HL.w j).get t) (pieceLegs HL j i t) := by
  unfold pieceLegs
  rw [H.pieceEquiv_pieceActHom]
  exact ReaderSystem.appendLegs_act g _ _ _ _ (fun t => (E.rs j).legs_act g _ t) (fun t => HL.legs_act g j _ t) t

/-- **The reader system of the pieces of a fused letter** (Lemma 15.17): the pieces `(i, c)`, read on the legs of the
reader `i` and on the legs of the cut `c`, permuted by the product action, over the slot of the reader. -/
abbrev pieceSys (HL : H.Legs) (j : Fin 2) : ReaderSystem X.base.slots (E.srt j) where
  n := Fintype.card (Fin (E.rs j).n × H.Cut j)
  w := (E.rs j).w ++ HL.w j
  w_nodup := HL.nodup j
  legs := pieceLegs HL j
  legs_injective := pieceLegs_injective HL j
  legs_surjective := pieceLegs_surjective HL j
  act := H.pieceActHom j
  legs_act g i t := pieceLegs_act HL g j i t
  principal i := (E.rs j).principal (H.pieceEquiv j i).1
  principal_act g i := by rw [H.pieceEquiv_pieceActHom]; exact (E.rs j).principal_act g _

variable (H)

/-- **The readers of the refined fused letters** in the record field: `E_c Θ_i` on the opened pair word, at the
numbered piece `(i, c)`. -/
abbrev pieceL (j : Fin 2) (i : Fin (Fintype.card (Fin (E.rs j).n × H.Cut j))) :
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K :=
  H.cutL j (H.pieceEquiv j i).2 * E.readerL j (H.pieceEquiv j i).1

/-- **The reader of a refined fused letter is the piece** `E_c Θ_i` on the coordinates of the fused letter. -/
theorem fusedReader_eq (HL : H.Legs) (j : Fin 2) (i : Fin (Fintype.card (Fin (E.rs j).n × H.Cut j))) :
    (X.fusedSys E.srt (pieceSys HL) H.pieceL).reader j i = H.pieceE j (H.pieceEquiv j i) :=
  (Matrix.submatrix_mul_equiv (H.cutL j (H.pieceEquiv j i).2) (E.readerL j (H.pieceEquiv j i).1)
    (cd2 (X := X) j) (cd2 (X := X) j) (cd2 (X := X) j)).symm

/-- The right action of a refined fused letter is that of the fused letter of the readers `Θ_i`. -/
theorem refined_rightAct (HL : H.Legs) (j : Fin 2) :
    (X.fusedSys E.srt (pieceSys HL) H.pieceL).rightAct j = (X.fusedSys E.srt E.rs E.readerL).rightAct j := rfl

/-- **The left law of the pieces.** -/
theorem pieceE_left (j : Fin 2) (p : Fin (E.rs j).n × H.Cut j)
    (u : Fin X.base.rdim × Fin (dimP (X := X) j)) (a₀ b₀ : Fin X.base.rdim) (y : Fin (dimP (X := X) j)) :
    ∑ t, H.pieceE j p u (t, y) * X.base.mul t (a₀, b₀) =
      ∑ s, ∑ y₁, X.base.mul u.1 (a₀, s) * (if y₁ = u.2 then 1 else 0) * H.pieceE j p (s, y₁) (b₀, y) := by
  have hN : ∀ x : Fin X.base.rdim → ℂ, (leftMulM X.mB x ⊗ₖ
      (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) *
        (H.cut j p.2 * X.legPairReader E.srt E.rs E.img E.act j p.1) =
      (H.cut j p.2 * X.legPairReader E.srt E.rs E.img E.act j p.1) * (leftMulM X.mB x ⊗ₖ
        (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) :=
    fun x => mul_comm_of_comm _ _ _ (H.left j p.2 x) (by
      let _ : ∀ t, Fintype (E.Λ j t) := E.fintypeΛ j
      exact finProdM_comm _ _ _ fun t => leftComm_of_left X.mB _ (fun r a b z =>
        actionReader_left X.mB X.mB_assoc (E.img j t ((E.rs j).legs p.1 t)) (E.act j t) r a b z) x)
  have h := left_of_leftComm X.mB _ hN (u.1, cd (X := X) j u.2) a₀ b₀ (cd (X := X) j y)
  have hm : (H.pieceE j p).map X.L.complexEmbedding =
      (H.cut j p.2 * X.legPairReader E.srt E.rs E.img E.act j p.1).submatrix (cd2 (X := X) j) (cd2 (X := X) j) := by
    rw [Matrix.map_mul, H.map_cutE, E.map_rL, Matrix.submatrix_mul_equiv]
  have he : ∀ a b, X.L.complexEmbedding (H.pieceE j p a b) =
      (H.cut j p.2 * X.legPairReader E.srt E.rs E.img E.act j p.1) (cd2 (X := X) j a) (cd2 (X := X) j b) :=
    fun a b => congrFun (congrFun hm a) b
  apply emb_injective
  simp only [map_sum, map_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, he, emb_mulMap]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact h

/-- **The reader clauses of the refined fused letters** (Lemmas 15.17 and 13.19). -/
theorem refinedLaws (HL : H.Legs) : ((X.pairGroupingSys E.srt (pieceSys HL) H.pieceL).fuseData).ReaderLaws where
  reader_left a i u a₀ b₀ y := by
    rw [H.fusedReader_eq HL a i]
    exact H.pieceE_left a _ u a₀ b₀ y
  reader_right a i := by
    rw [H.fusedReader_eq HL a i, H.refined_rightAct HL a]
    exact H.pieceE_right a _
  reader_herm a i := by
    rw [H.fusedReader_eq HL a i]
    exact H.pieceE_herm a _
  reader_orth a i i' := by
    let _ : DecidableEq (H.Cut a) := H.decEqCut a
    rw [H.fusedReader_eq HL a i, H.fusedReader_eq HL a i']
    exact (H.pieceE_orth a _ _).trans (if_congr (H.pieceEquiv a).injective.eq_iff rfl rfl)
  reader_sum a := by
    let _ : Fintype (H.Cut a) := H.fintypeCut a
    let _ : DecidableEq (H.Cut a) := H.decEqCut a
    have hc : ∑ c, H.cutE a c = 1 := by convert H.cutE_sum a
    have h1 : ∑ p, H.pieceE a p = 1 :=
      (Fintype.sum_prod_type _).trans ((by simp only [← Finset.sum_mul, hc, Matrix.one_mul] :
        ∑ i, ∑ c, H.cutE a c * E.rL a i = ∑ i, E.rL a i).trans (E.rL_sum a))
    exact (Finset.sum_congr rfl fun i _ => H.fusedReader_eq HL a i).trans
      ((Equiv.sum_comp (H.pieceEquiv a) (H.pieceE a)).trans h1)
  reader_slotAction a i g := by
    have e := (H.fusedReader_eq HL a (H.pieceActHom a g i)).trans
      (congrArg (H.pieceE a) (H.pieceEquiv_pieceActHom g a i))
    rw [H.fusedReader_eq HL a i]
    exact (H.pieceE_slotAction g a _).trans (congrArg (· * _) e.symm)

/-- **The refined fused inputs** (Section 15): the inputs of Theorem 15.1 on the fused datum whose readers are
the pieces `E_c Θ_i`, read on the slots and the legs of the cuts. -/
abbrev refinedInputs (HL : H.Legs) : OddRecordInputs D period :=
  X.fusedInputsSys E.srt (pieceSys HL) H.pieceL (H.refinedLaws HL)

/-- The readers of the refined datum are the reader pieces over the field. -/
theorem refinedInputs_reader (HL : H.Legs) (j : Fin 2)
    (i : Fin (Fintype.card (Fin (E.rs j).n × H.Cut j))) :
    (H.refinedInputs HL).datum.reader j i = H.pieceE j (H.pieceEquiv j i) :=
  H.fusedReader_eq HL j i

end HeadCuts

end ExtendedReaders

end Generic

section Places

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd}

namespace ExtendedReaders

open SymPlGH.Evaluation.Odd.Codes (placeSlice)


/-- The slots of a pair of places of the sorts `s_L`, `s_R`. -/
def placeLegs (sL sR : Bool ⊕ (openedNewCodes Dt L).τ) (c : Fin (X.base.slots sL) × Fin (X.base.slots sR)) :
    (t : Fin [sL, sR].length) → Fin (X.base.slots ([sL, sR].get t))
  | ⟨0, _⟩ => c.1
  | ⟨1, _⟩ => c.2
  | ⟨n + 2, h⟩ => absurd h (by simp)

/-- The legs of the pairs of places of two sorts are distinct. -/
theorem placeLegs_injective (sL sR : Bool ⊕ (openedNewCodes Dt L).τ) :
    Function.Injective (placeLegs (X := X) sL sR) := fun c c' h =>
  Prod.ext (congrFun h ⟨0, by simp⟩) (congrFun h ⟨1, by simp⟩)

/-- Every family of legs on the two sorts is the legs of a pair of places. -/
theorem placeLegs_surjective (sL sR : Bool ⊕ (openedNewCodes Dt L).τ) :
    Function.Surjective (placeLegs (X := X) sL sR) := fun l =>
  ⟨(l ⟨0, by simp⟩, l ⟨1, by simp⟩), funext fun t => match t with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨n + 2, h⟩ => absurd h (by simp)⟩

/-- The legs of a moved pair of places are the moved legs. -/
theorem placeLegs_act (sL sR : Bool ⊕ (openedNewCodes Dt L).τ) (g : X.base.Perms)
    (c : Fin (X.base.slots sL) × Fin (X.base.slots sR)) :
    ∀ t, placeLegs (X := X) sL sR (g sL c.1, g sR c.2) t = g ([sL, sR].get t) (placeLegs sL sR c t)
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨n + 2, h⟩ => absurd h (by simp)

variable (E : X.ExtendedReaders)

/-- **The legs of the head cuts of two old codes** (Lemma 15.17): the cut `(i_L, i_R)` is read on the slots `i_L`, `i_R`
of the sorts `s_L`, `s_R`. -/
def HeadCuts.placesLegs (sL sR : Bool ⊕ (openedNewCodes Dt L).τ)
    (ρL : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code sL).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (ρR : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code sR).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (hρL : ∀ j, ((openedNewCodes Dt L).family.code sL).PlaceAction (ρL j))
    (hρR : ∀ j, ((openedNewCodes Dt L).family.code sR).PlaceAction (ρR j))
    (hcross : ∀ j iL iR, X.placeCut sL (ρL j) iL * X.placeCut sR (ρR j) iR =
      X.placeCut sR (ρR j) iR * X.placeCut sL (ρL j) iL)
    (hcommL : ∀ j iL i, X.placeCut sL (ρL j) iL * X.legPairReader E.srt E.rs E.img E.act j i =
      X.legPairReader E.srt E.rs E.img E.act j i * X.placeCut sL (ρL j) iL)
    (hcommR : ∀ j iR i, X.placeCut sR (ρR j) iR * X.legPairReader E.srt E.rs E.img E.act j i =
      X.legPairReader E.srt E.rs E.img E.act j i * X.placeCut sR (ρR j) iR)
    (hrightL : ∀ j iL, actionReader R'.toSlotFrame.mul (R'.copyImage sL iL) (fun h => (placeSlice (ρL j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader R'.toSlotFrame.mul (R'.copyImage sL iL) (fun h => (placeSlice (ρL j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hrightR : ∀ j iR, actionReader R'.toSlotFrame.mul (R'.copyImage sR iR) (fun h => (placeSlice (ρR j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader R'.toSlotFrame.mul (R'.copyImage sR iR) (fun h => (placeSlice (ρR j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hmem : ∀ j iL iR p q,
      (X.placeCut sL (ρL j) iL * X.placeCut sR (ρR j) iR) p q ∈ X.L.complexEmbedding.range)
    (hnodup : ∀ j, ((E.rs j).w ++ ([sL, sR] : List X.base.sorts)).Nodup) :
    (HeadCuts.ofPlaces E sL sR ρL ρR hρL hρR hcross hcommL hcommR hrightL hrightR hmem).Legs where
  w _ := [sL, sR]
  legs _ := placeLegs sL sR
  legs_injective _ := placeLegs_injective sL sR
  legs_surjective _ := placeLegs_surjective sL sR
  legs_act g _ c t := placeLegs_act sL sR g c t
  nodup := hnodup

end ExtendedReaders

end Places

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
