module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightRelations
public import SymPlGH.Evaluation.Frames.CableBraid
public import SymPlGH.Core.ProbeHalfBraidReversed
public import SymPlGH.Evaluation.Odd.Fine.WordCodeCarrier

/-!
# A strand passing back through the opened codes, and the regrouping (Section 15)

Section 13 (crossings extend to words by cabling. Interchanging disjoint crossings, the braid relations
and inverse cancellations give the permutation laws. The single-strand naturalities give naturality for all
these diagrams and their restrictions), Lemma 15.17 (the presentation of `A` over `K′`: the pairs of the
later codes pass back through the cell words of the earlier ones, the middle crossings being the relative symmetries
at those slots), Section 15.

A strand `Y` passes back through cables (a `MatrixPassNatural` passage). For the right actions of K′ on the
presentation, the multiplier passes back through the opened codes of the new points; this module proves that the
isometries of the new codes and the regrouping of their pairs are natural for that passage.

* `matrixPassNatural_ofEquiv`, `strandBlock`, `matrixPassNatural_iff_strand`, `strandBlock_successiveCablePassage`,
  `unitPass`: naturality along a bijection of the cables, by blocks; the operator of a passage on the cable with the
  labels of the strand fixed, and naturality by these operators;
* `codeCarrier F s`: a code of the family as a carrier, passed by the codes by their crossings; `halfBraid_slot`,
  `halfBraid_slotPairs`, `halfBraid_regroup`: the half-braids of the pairs, a cell word and a code passing back
  through both (the adjoint of the braid of the code and the slot through the carrier, reversed);
  `halfBraid_slotPairs_strand`: the same for any strand with half-braids with the slots of each sort;
* `openedPassV`, `openedListPassV`, `regroupPassV`, `regroup_natural`: a strand passing back through an opened code,
  through a list of opened codes, and through the regrouped list; the regrouping is natural for these passages;
* `listSrc`, `listEmb_natural`: a strand passing back through a word of new codes; the isometries of the new codes are
  natural when they are letter by letter;
* `oldCellPass`, `mixF`, `mixBack`, `codePassOpened_eq`, `mixOpened_natural`, `oldStrand_natural`: an old code
  passing back through the cell words and the new codes; by (F2) for the old codes (`RelMixOpened`), the isometries
  and the regrouping are natural for an old code passing back through a word of new codes and through the regrouped
  list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Matrix Kronecker

/-! ### Naturality by blocks: bijections of the cable, and the blocks of the strand -/

section Generic

variable {Y U V : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- **A bijection of the cable labels is natural** for two passages with the same blocks along it. -/
theorem matrixPassNatural_ofEquiv {source : Matrix (Y × U) (U × Y) ℂ} {target : Matrix (Y × V) (V × Y) ℂ}
    (e : U ≃ V) (h : ∀ a b, passageBlock target (e a) (e b) = passageBlock source a b) :
    MatrixPassNatural source target (ofEquiv e) := by
  rw [matrixPassNatural_iff_block]
  intro v u
  obtain ⟨v, rfl⟩ := e.surjective v
  simp only [ofEquiv_apply, Equiv.apply_eq_iff_eq, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact h v u

/-- **The operator of a passage on the cable**, with the labels of the strand fixed. -/
def strandBlock (P : Matrix (Y × U) (U × Y) ℂ) (y y' : Y) : Matrix U U ℂ := fun u u' => P (y, u) (u', y')

/-- **Naturality by the blocks of the strand.** -/
theorem matrixPassNatural_iff_strand (source : Matrix (Y × U) (U × Y) ℂ) (target : Matrix (Y × V) (V × Y) ℂ)
    (M : Matrix V U ℂ) :
    MatrixPassNatural source target M ↔ ∀ y y', strandBlock target y y' * M = M * strandBlock source y y' := by
  have l : ∀ y y' v u, (target * (M ⊗ₖ (1 : Matrix Y Y ℂ))) (y, v) (u, y') = (strandBlock target y y' * M) v u := by
    intro y y' v u
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, strandBlock]
  have r : ∀ y y' v u, (((1 : Matrix Y Y ℂ) ⊗ₖ M) * source) (y, v) (u, y') = (M * strandBlock source y y') v u := by
    intro y y' v u
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, strandBlock]
  constructor
  · intro h y y'
    ext v u
    rw [← l, ← r]
    exact congrFun (congrFun h (y, v)) (u, y')
  · intro h
    unfold MatrixPassNatural
    ext ⟨y, v⟩ ⟨u, y'⟩
    rw [l, r, h]

/-- **The blocks of the strand of a successive passage** are sums of Kronecker products over the label of the strand
between the two cables. -/
theorem strandBlock_successiveCablePassage {S : Type} [Fintype S] (L : Matrix (Y × U) (U × Y) ℂ)
    (R : Matrix (Y × S) (S × Y) ℂ) (y y' : Y) :
    strandBlock (successiveCablePassage L R) y y' = ∑ i, strandBlock L y i ⊗ₖ strandBlock R i y' := by
  ext ⟨u, s⟩ ⟨v, t⟩
  simp only [strandBlock, successiveCablePassage, passageBlock, Matrix.mul_apply, Matrix.sum_apply, kroneckerMap_apply]

/-- **The passage of a strand through no cable.** -/
def unitPass : Matrix (Y × Unit) (Unit × Y) ℂ := Matrix.of fun a b => if a.1 = b.2 then 1 else 0

/-- Every block of the passage through the unit is the identity. -/
theorem passageBlock_unitPass (u u' : Unit) : passageBlock (unitPass (Y := Y)) u u' = 1 := by
  ext y z
  simp [passageBlock, unitPass, Matrix.one_apply]

end Generic

/-! ### A code as a carrier; the half-braids of the pairs, a cell word and a code -/

section CodeCarrier

variable (F : CodeFamily Bool)

/-- **A code of the family as a carrier**: the codes pass it by their crossings. -/
def codeCarrier (s : Bool) : F.Carrier (F.X s) where
  pass b := F.cross b s
  unitary b := F.unitary b s
  magic b := F.magic b s
  braid b b' := F.braid b b' s

variable {F} {W : Type} [Fintype W] [DecidableEq W]

/-- **A slot passing a carrier, with a code passing back through both**: the half-braid read from the braid of the
code and the slot through the carrier. -/
theorem halfBraid_slot (Pc : F.Carrier W) (s b : Bool) : ProbeHalfBraid (Pc.pass b) (F.cross b s) (Pc.pass s)ᴴ := by
  have h := (Pc.braid s b).adjoint_all
  rw [← F.opposite s b] at h
  have h' := h.reversed (by rw [conjTranspose_conjTranspose]; exact (Pc.unitary b).2)
    (by rw [conjTranspose_conjTranspose]; exact (Pc.unitary b).1)
  rwa [conjTranspose_conjTranspose] at h'

/-- **The pairs passing a carrier, with a strand passing back through both**: from the half-braids of the strand
with the slots of each sort. -/
theorem halfBraid_slotPairs_strand {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier W) (V : F.Carrier Y)
    (X : Matrix (Y × W) (W × Y) ℂ) (h : ∀ b, ProbeHalfBraid (Pc.pass b) (V.pass b) X) : ∀ n : ℕ,
    ProbeHalfBraid (slotPairsPass Pc n) (slotPairsPass V n) X
  | 0 => by
    have hR : ∀ a b : Fin 0 → F.X false × F.X true, passageBlock (slotPairsPass V 0) a b = 1 := by
      intro a b
      ext y z
      simp [passageBlock, slotPairsPass, Matrix.one_apply]
    intro p u q v
    simp only [hR, Matrix.one_mul, Matrix.mul_one]
    simp [slotPairsPass, Fintype.sum_prod_type, ite_smul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  | n + 1 =>
    Frames.ProbeHalfBraid.reindexPass (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm
      (Frames.ProbeHalfBraid.jointPass (Frames.ProbeHalfBraid.jointPass (h false) (h true))
        (halfBraid_slotPairs_strand Pc V X h n))

/-- The same for `n` pairs of slots. -/
theorem halfBraid_slotPairs (Pc : F.Carrier W) (s : Bool) (n : ℕ) :
    ProbeHalfBraid (slotPairsPass Pc n) (slotPairsPass (codeCarrier F s) n) (Pc.pass s)ᴴ :=
  halfBraid_slotPairs_strand Pc (codeCarrier F s) _ (fun b => halfBraid_slot Pc s b) n

/-- **The pairs passing back through a cell word, with a code passing back through both** (the regrouping). -/
theorem halfBraid_regroup (Pc : F.Carrier W) (s : Bool) (n : ℕ) :
    ProbeHalfBraid (slotPairsPass Pc n)ᴴ (Pc.pass s)ᴴ (slotPairsPass (codeCarrier F s) n) :=
  (halfBraid_slotPairs Pc s n).reversed (slotPairsPass_unitary Pc n).1 (slotPairsPass_unitary Pc n).2

end CodeCarrier

/-! ### A strand passing back through opened codes, and through the regrouped list -/

section Regroup

variable {F : CodeFamily Bool} {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Pcar : ∀ a, F.Carrier (Yl a)) {τ : Type} (I : τ → Type) [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)
  (XV : ∀ u : Word L, Matrix (Y × Fine.wordTy Yl u) (Fine.wordTy Yl u × Y) ℂ)

/-- **A strand passing back through an opened code**: its cell word, then its pair, in the opened coordinates. -/
def openedPassV (t : τ) : Matrix (Y × I t) (I t × Y) ℂ :=
  (successiveCablePassage (slotPairPass V) (XV (lw t))).submatrix (Prod.map id (eI t)) (Prod.map (eI t) id)

/-- **A strand passing back through a list of opened codes**, the last first. -/
def openedListPassV : ∀ ts : List τ, Matrix (Y × wordOf I ts) (wordOf I ts × Y) ℂ
  | [] => unitPass
  | t :: ts => successiveCablePassage (openedPassV I lw eI V XV t) (openedListPassV ts)

/-- **A strand passing back through the regrouped list**: the cell words, then the pairs. -/
def regroupPassV (ts : List τ) :
    Matrix (Y × ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts)))
      (((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts)) × Y) ℂ :=
  successiveCablePassage (slotPairsPass V ts.length) (XV (regroupWord lw ts))

/-- The opened passage of the strand through the code `t` is natural for the identification `eI t`, with the passage
through a slot pair followed by the cable of the cell word of `t`. -/
theorem openedPassV_natural (t : τ) :
    MatrixPassNatural (openedPassV I lw eI V XV t) (successiveCablePassage (slotPairPass V) (XV (lw t)))
      (ofEquiv (eI t)) :=
  matrixPassNatural_ofEquiv (eI t) (fun _ _ => rfl)

/-- **The regrouping is natural for a strand passing back** through the opened codes and through the regrouped list,
when the strand passes the tensors of cell words letter by letter and the pairs pass back through a cell word
naturally for it. -/
theorem regroup_natural (H0 : ∀ a b, passageBlock (XV .empty) a b = 1)
    (H1 : ∀ u v, XV (.tensor u v) = successiveCablePassage (XV u) (XV v))
    (H2 : ∀ u n, ProbeHalfBraid (slotPairsPass (Fine.wordCar Pcar u) n)ᴴ (XV u) (slotPairsPass V n)) :
    ∀ ts : List τ, MatrixPassNatural (openedListPassV I lw eI V XV ts) (regroupPassV lw V XV ts)
      (regroupMat Pcar I lw eI ts)
  | [] => by
    have i1 : Unique ((Fin ([] : List τ).length → F.X false × F.X true) ×
        Fine.wordTy Yl (regroupWord lw ([] : List τ))) :=
      { default := (fun i => i.elim0, ()), uniq := fun x => Prod.ext (funext fun i => i.elim0) rfl }
    have i2 : Unique (wordOf I ([] : List τ)) := inferInstanceAs (Unique Unit)
    have hS : ∀ f g : Fin 0 → F.X false × F.X true, passageBlock (slotPairsPass V 0) f g = 1 := by
      intro f g
      ext y z
      simp [passageBlock, slotPairsPass, Matrix.one_apply]
    have hT : ∀ a b, passageBlock (regroupPassV lw V XV []) a b = 1 := by
      intro a b
      have h1 := hS a.1 b.1
      have h2 : passageBlock (XV Word.empty) a.2 b.2 = 1 := H0 a.2 b.2
      exact (congrArg₂ (· * ·) h1 h2).trans (Matrix.one_mul 1)
    have hU : ∀ a b, passageBlock (openedListPassV I lw eI V XV []) a b = 1 := fun a b => passageBlock_unitPass a b
    have hM : ∀ a b, regroupMat Pcar I lw eI [] a b = 1 := fun _ _ => rfl
    rw [matrixPassNatural_iff_block]
    intro v u
    rw [Fintype.sum_unique, Fintype.sum_unique, hM, hM, hT, hU]
  | t :: ts => by
    have s4 : MatrixPassNatural (openedListPassV I lw eI V XV (t :: ts))
        (successiveCablePassage (successiveCablePassage (slotPairPass V) (XV (lw t))) (regroupPassV lw V XV ts))
        (ofEquiv (eI t) ⊗ₖ regroupMat Pcar I lw eI ts) :=
      (openedPassV_natural I lw eI V XV t).kronecker (regroup_natural H0 H1 H2 ts)
    have s3 : MatrixPassNatural
        (successiveCablePassage (successiveCablePassage (slotPairPass V) (XV (lw t))) (regroupPassV lw V XV ts))
        (successiveCablePassage (slotPairPass V) (successiveCablePassage
          (successiveCablePassage (XV (lw t)) (slotPairsPass V ts.length)) (XV (regroupWord lw ts))))
        (ofEquiv ((Equiv.prodAssoc (F.X false × F.X true) (Fine.wordTy Yl (lw t))
            ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))).trans
          ((Equiv.refl (F.X false × F.X true)).prodCongr (Equiv.prodAssoc (Fine.wordTy Yl (lw t))
            (Fin ts.length → F.X false × F.X true) (Fine.wordTy Yl (regroupWord lw ts))).symm))) := by
      refine matrixPassNatural_ofEquiv _ ?_
      rintro ⟨⟨p, w⟩, f, d⟩ ⟨⟨p', w'⟩, f', d'⟩
      show passageBlock (slotPairPass V) p p' * ((passageBlock (XV (lw t)) w w' *
          passageBlock (slotPairsPass V ts.length) f f') * passageBlock (XV (regroupWord lw ts)) d d') =
        (passageBlock (slotPairPass V) p p' * passageBlock (XV (lw t)) w w') *
          (passageBlock (slotPairsPass V ts.length) f f' * passageBlock (XV (regroupWord lw ts)) d d')
      simp only [Matrix.mul_assoc]
    have hB := (probeHalfBraid_iff_cableNatural _ _ _).mp (H2 (lw t) ts.length)
    have s2 := (MatrixPassNatural.one (slotPairPass V)).kronecker
      (hB.kronecker (MatrixPassNatural.one (XV (regroupWord lw ts))))
    have s1 : MatrixPassNatural
        (successiveCablePassage (slotPairPass V) (successiveCablePassage
          (successiveCablePassage (slotPairsPass V ts.length) (XV (lw t))) (XV (regroupWord lw ts))))
        (successiveCablePassage (slotPairsPass V (ts.length + 1))
          (successiveCablePassage (XV (lw t)) (XV (regroupWord lw ts))))
        (ofEquiv (((Equiv.refl (F.X false × F.X true)).prodCongr
          (Equiv.prodAssoc (Fin ts.length → F.X false × F.X true) (Fine.wordTy Yl (lw t))
            (Fine.wordTy Yl (regroupWord lw ts)))).trans
          ((Equiv.prodAssoc (F.X false × F.X true) (Fin ts.length → F.X false × F.X true)
            (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts))).symm.trans
            ((Fin.consEquiv fun _ : Fin (ts.length + 1) => F.X false × F.X true).prodCongr
              (Equiv.refl (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts))))))) := by
      refine matrixPassNatural_ofEquiv _ ?_
      rintro ⟨p, ⟨f, w⟩, d⟩ ⟨p', ⟨f', w'⟩, d'⟩
      have ht : ∀ (q : F.X false × F.X true) (g : Fin ts.length → F.X false × F.X true),
          Fin.tail ((Fin.consEquiv fun _ : Fin (ts.length + 1) => F.X false × F.X true) (q, g)) = g :=
        fun q g => Fin.tail_cons (α := fun _ : Fin (ts.length + 1) => F.X false × F.X true) q g
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.prodAssoc_apply,
        Equiv.prodAssoc_symm_apply, Fin.consEquiv_apply, passageBlock_successiveCablePassage,
        slotPairsPass_block_succ, Fin.cons_zero, Fin.tail_cons, ht, Matrix.mul_assoc]
    have hreg : regroupPassV lw V XV (t :: ts) = successiveCablePassage (slotPairsPass V (ts.length + 1))
        (successiveCablePassage (XV (lw t)) (XV (regroupWord lw ts))) :=
      congrArg (successiveCablePassage (slotPairsPass V (ts.length + 1))) (H1 (lw t) (regroupWord lw ts))
    rw [hreg]
    exact ((s1.mul s2).mul s3).mul s4

end Regroup

/-! ### A strand passing back through words of new codes -/

section ListEmb

variable {F : CodeFamily Bool} {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ} (I : τ → Type) [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)
  (XV : ∀ u : Word L, Matrix (Y × Fine.wordTy Yl u) (Fine.wordTy Yl u × Y) ℂ)
  (src : ∀ t, Matrix (Y × (G.code t).H) ((G.code t).H × Y) ℂ)

/-- **A strand passing back through a word of new codes**, letter by letter, the last first. -/
def listSrc : ∀ ts : List τ, Matrix (Y × G.word ts) (G.word ts × Y) ℂ
  | [] => unitPass
  | t :: ts => successiveCablePassage (src t) (listSrc ts)

/-- **The isometries of the new codes are natural** for a strand passing back through a word of new codes and through
its opened codes, when they are natural letter by letter. -/
theorem listEmb_natural (embP : ∀ t, Matrix (I t) (G.code t).H ℂ)
    (hT : ∀ t, MatrixPassNatural (src t) (openedPassV I lw eI V XV t) (embP t)) :
    ∀ ts : List τ, MatrixPassNatural (listSrc src ts) (openedListPassV I lw eI V XV ts) (FrameChain.listEmb embP ts)
  | [] => by
    rw [matrixPassNatural_iff_block]
    rintro ⟨⟩ ⟨⟩
    rfl
  | t :: ts => (hT t).kronecker (listEmb_natural embP hT ts)

end ListEmb

/-! ### An old code passing back through the opened codes -/

section OldStrand

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **An old code passing back through a cell word.** -/
abbrev oldCellPass (s : Bool) (u : Word L) : Matrix (F.X s × Fine.wordTy Yl u) (Fine.wordTy Yl u × F.X s) ℂ :=
  ((Fine.wordCar Pcar u).pass s)ᴴ

/-- The passage of an old cell through a tensor word is the successive passage through the two factors. -/
theorem oldCellPass_tensor (s : Bool) (u v : Word L) :
    oldCellPass F Pcar s (.tensor u v) = successiveCablePassage (oldCellPass F Pcar s u) (oldCellPass F Pcar s v) :=
  successiveCarrierPassage_adjoint _ _

/-- The passage of a code back through no carrier. -/
theorem passageBlock_unitC_adjoint (s : Bool) (u u' : Unit) :
    passageBlock ((CodeFamily.Carrier.unitC F).pass s)ᴴ u u' = 1 := by
  ext x y
  simp only [passageBlock, Matrix.conjTranspose_apply, CodeFamily.Carrier.unitC, coordinateCodeExchange,
    Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : x = y
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- Every block of the passage of an old cell through the empty word is `1`. -/
theorem oldCellPass_empty (s : Bool) (a b : Fine.wordTy Yl (Word.empty : Word L)) :
    passageBlock (oldCellPass F Pcar s .empty) a b = 1 :=
  passageBlock_unitC_adjoint F s a b

/-- **An old code passing a new code**, on the points of the old code. -/
def mixF (s : Bool) (t : τ) : Matrix ((G.code t).H × F.X s) (F.X s × (G.code t).H) ℂ := M.mix s t

/-- **An old code passing back through a new code**, on the range of the new code. -/
def mixBack (s : Bool) (t : τ) : Matrix (F.X s × (G.code t).H) ((G.code t).H × F.X s) ℂ :=
  (mixF F G M s t)ᴴ * ((G.code t).P ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ))

/-- **An old code passing an opened word**, with the old code as a carrier of the pair: the adjoint of the old code
passing back through the cell word, then through the pair. -/
theorem codePassOpened_eq (s : Bool) (u : Word L) :
    codePassOpened F Pcar s u =
      (successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s u))ᴴ := by
  ext i j
  show star (successiveCablePassage (codePassPair F s)ᴴ ((Fine.wordCar Pcar u).pass s)ᴴ j i) =
    star (successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s u) j i)
  rw [show (codePassPair F s)ᴴ = slotPairPass (codeCarrier F s) from conjTranspose_conjTranspose _]
  rfl

/-- The passage through a slot pair followed by the passage of an old cell through a word is unitary. -/
theorem oldOpenedPass_unitary (s : Bool) (u : Word L) :
    (successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s u))ᴴ *
        successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s u) = 1 ∧
      successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s u) *
        (successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s u))ᴴ = 1 := by
  have r1 : (oldCellPass F Pcar s u)ᴴ * oldCellPass F Pcar s u = 1 := by
    show (((Fine.wordCar Pcar u).pass s)ᴴ)ᴴ * ((Fine.wordCar Pcar u).pass s)ᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact ((Fine.wordCar Pcar u).unitary s).2
  have r2 : oldCellPass F Pcar s u * (oldCellPass F Pcar s u)ᴴ = 1 := by
    show ((Fine.wordCar Pcar u).pass s)ᴴ * (((Fine.wordCar Pcar u).pass s)ᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact ((Fine.wordCar Pcar u).unitary s).1
  exact successiveCablePassage_unitary _ _ (slotPairPass_unitary (codeCarrier F s)).1
    (slotPairPass_unitary (codeCarrier F s)).2 r1 r2

/-- **(F2) backwards for the old codes**: an old code passing back through a new code, on its range, is natural for
the isometry of the code, with the old code passing back through the opened code. -/
theorem mixOpened_natural (h : FrameChain.RelMixOpened F G M Pcar emb lw eI) (s : Bool) (t : τ) :
    MatrixPassNatural (mixBack F G M s t) (openedPassV I lw eI (codeCarrier F s) (oldCellPass F Pcar s) t)
      (emb t * (G.code t).P) := by
  have hm := h s t
  rw [codePassOpened_eq F Pcar s (lw t)] at hm
  have hmF : (emb t ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * mixF F G M s t =
      (successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
        (Prod.map (eI t) id) (Prod.map id (eI t)) * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ emb t) := hm
  have hmu : mixF F G M s t * (mixF F G M s t)ᴴ = 1 := (M.laws s t).coiso
  have hsupp : (mixF F G M s t)ᴴ * ((G.code t).P ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) =
      ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (G.code t).P) * (mixF F G M s t)ᴴ := (M.laws_adj s t).support
  have hcu := oldOpenedPass_unitary F Pcar s (lw t)
  have hQu : ((successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
        (Prod.map (eI t) id) (Prod.map id (eI t)))ᴴ *
      (successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
        (Prod.map (eI t) id) (Prod.map id (eI t)) = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_conjTranspose,
      show (successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
          (Prod.map (eI t) id) (Prod.map id (eI t)) =
        (successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
          ((eI t).prodCongr (Equiv.refl _)) (Prod.map id (eI t)) from rfl,
      show (successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t))).submatrix
          (Prod.map id (eI t)) (Prod.map (eI t) id) =
        (successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t))).submatrix
          (Prod.map id (eI t)) ((eI t).prodCongr (Equiv.refl _)) from rfl,
      submatrix_mul_equiv, hcu.2]
    exact submatrix_one_equiv ((Equiv.refl _).prodCongr (eI t))
  have hO : openedPassV I lw eI (codeCarrier F s) (oldCellPass F Pcar s) t =
      ((successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
        (Prod.map (eI t) id) (Prod.map id (eI t)))ᴴ := by
    rw [conjTranspose_submatrix, conjTranspose_conjTranspose]
    rfl
  have hback : ((successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
        (Prod.map (eI t) id) (Prod.map id (eI t)))ᴴ * (emb t ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) =
      ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ emb t) * (mixF F G M s t)ᴴ := by
    calc ((successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
          (Prod.map (eI t) id) (Prod.map id (eI t)))ᴴ * (emb t ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ))
        = ((successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
            (Prod.map (eI t) id) (Prod.map id (eI t)))ᴴ *
            ((emb t ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * (mixF F G M s t * (mixF F G M s t)ᴴ)) := by
          rw [hmu, Matrix.mul_one]
      _ = ((successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
            (Prod.map (eI t) id) (Prod.map id (eI t)))ᴴ *
            ((emb t ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * mixF F G M s t) * (mixF F G M s t)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = ((successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
            (Prod.map (eI t) id) (Prod.map id (eI t)))ᴴ *
            (successiveCablePassage (slotPairPass (codeCarrier F s)) (oldCellPass F Pcar s (lw t)))ᴴ.submatrix
              (Prod.map (eI t) id) (Prod.map id (eI t)) *
            ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ emb t) * (mixF F G M s t)ᴴ := by
          rw [hmF]
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ emb t) * (mixF F G M s t)ᴴ := by
          rw [hQu, Matrix.one_mul]
  have hPP : ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (G.code t).P) * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (G.code t).P) =
      (1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (G.code t).P := by
    rw [← mul_kronecker_mul, Matrix.mul_one, (G.code t).idem]
  have e1 : (emb t * (G.code t).P) ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ) =
      (emb t ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * ((G.code t).P ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have e2 : (1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (emb t * (G.code t).P) =
      ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ emb t) * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (G.code t).P) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  unfold MatrixPassNatural mixBack
  rw [hO, e1, e2, ← Matrix.mul_assoc, hback, Matrix.mul_assoc, hsupp, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (G.code t).P), hPP]

/-- **KEY-old in passage form**: an old code passing back through a word of new codes, on the ranges of the codes, is
natural for the isometries and the regrouping, with the old code passing back through the regrouped list. -/
theorem oldStrand_natural (h : FrameChain.RelMixOpened F G M Pcar emb lw eI) (s : Bool) (ts : List τ) :
    MatrixPassNatural (listSrc (mixBack F G M s) ts)
      (regroupPassV lw (codeCarrier F s) (oldCellPass F Pcar s) ts)
      (regroupMat Pcar I lw eI ts * FrameChain.listEmb (fun t => emb t * (G.code t).P) ts) :=
  (regroup_natural Pcar I lw eI (codeCarrier F s) (oldCellPass F Pcar s) (oldCellPass_empty F Pcar s)
      (oldCellPass_tensor F Pcar s) (fun u n => halfBraid_regroup (Fine.wordCar Pcar u) s n) ts).mul
    (listEmb_natural I lw eI (codeCarrier F s) (oldCellPass F Pcar s) (mixBack F G M s) _
      (mixOpened_natural F G M Pcar emb lw eI h s) ts)

end OldStrand

end SymPlGH.Evaluation.Odd.Codes
