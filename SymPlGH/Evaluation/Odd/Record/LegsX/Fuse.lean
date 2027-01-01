module

public import SymPlGH.Evaluation.Odd.Record.LegsX.Record
public import SymPlGH.Evaluation.Odd.Record.FusionTensor
public import SymPlGH.Evaluation.Odd.Record.LegsX.AdjointDatum

/-!
# The leg expansion followed by the fusion of its words

Lemma 15.17 (the pair readers), Lemma 15.18.

Let `X` be a leg expansion of a datum `R` whose words are words of fused letters: fused words `fw k` of letters of `R`
and, for every letter `a`, a word `g a` of fused letters with `flatWords fw (g a) = X.word a` (`RecordDatum.Grouping`).
The coupons of the expanded datum closed under adjoints `R.expandAdj X` are then written on words of fused
letters (`Grouping.fuseData`), and the leg expansion followed by the fusion is a leg expansion of `R` into the datum
with the rotations of the fused datum (`Grouping.legMapTo`): the map of a letter is `iso a` read on the coordinates
of the fused letters, and the fused coupons are the expanded coupons read on them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Bend
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The words of a leg expansion as words of fused letters**, with the sorts and readers of the fused letters. -/
structure Grouping (X : R.LegExpansion) where
  n : ℕ
  fw : Fin n → List (Fin R.letters)
  fdual : Fin n → Fin n
  fw_dual : ∀ k, fw (fdual k) = R.revDual (fw k)
  fdual_fdual : ∀ k, fdual (fdual k) = k
  sort : Fin n → R.sorts
  /-- The readers of a fused letter with the slot permutations on them (as `FuseData.readerSys`). -/
  readerSys : (k : Fin n) → ReaderSystem R.slots (sort k) := fun k => ReaderSystem.ofSort R.slots (sort k)
  reader : ∀ k, Fin (readerSys k).n →
    Matrix (Fin R.rdim × WordIdx R.letterDim (fw k)) (Fin R.rdim × WordIdx R.letterDim (fw k)) L.K
  g : Fin R.letters → List (Fin n)
  hg : ∀ a, flatWords fw (g a) = X.word a

namespace Grouping

variable {X : R.LegExpansion} (G : Grouping X)

theorem flat_group : ∀ u : List (Fin R.letters),
    flatWords G.fw (LegsX.flatWord G.g u) = Legs.flatWord X.word u
  | [] => rfl
  | a :: u => by
    rw [LegsX.flatWord_cons, flatWords_append, G.hg a, flat_group u]
    rfl


/-- **The coupons of the expanded datum on words of fused letters.** -/
abbrev fuseData : (R.expandAdj X).FuseData where
  n := G.n
  word := G.fw
  dual := G.fdual
  word_dual := G.fw_dual
  sort := G.sort
  readerSys := G.readerSys
  reader := G.reader
  couponIn j := if h : j.val < R.signature.coupons then LegsX.flatWord G.g (R.signature.input ⟨j.val, h⟩) else
    LegsX.flatWord G.g (R.signature.output ⟨j.val - R.signature.coupons, by
      have := j.2; change j.val < R.signature.coupons + R.signature.coupons at this; omega⟩)
  couponOut j := if h : j.val < R.signature.coupons then LegsX.flatWord G.g (R.signature.output ⟨j.val, h⟩) else
    LegsX.flatWord G.g (R.signature.input ⟨j.val - R.signature.coupons, by
      have := j.2; change j.val < R.signature.coupons + R.signature.coupons at this; omega⟩)
  couponIn_flat j := by
    by_cases h : j.val < R.signature.coupons
    · simp only [h, dite_true]; simp only [expandAdj, h, dite_true]; exact G.flat_group _
    · simp only [h, dite_false]; simp only [expandAdj, h, dite_false]; exact G.flat_group _
  couponOut_flat j := by
    by_cases h : j.val < R.signature.coupons
    · simp only [h, dite_true]; simp only [expandAdj, h, dite_true]; exact G.flat_group _
    · simp only [h, dite_false]; simp only [expandAdj, h, dite_false]; exact G.flat_group _

/-- The fused datum. -/
abbrev fused : RecordDatum L := (R.expandAdj X).fuse (G.fuseData)

theorem fused_dual_dual : ∀ k, (G.fused).dual ((G.fused).dual k) = k := G.fdual_fdual

/-- The map of a letter into its word of fused letters: `iso a` on the coordinates of the fused letters. -/
def isoF (a : Fin R.letters) : Matrix (WordIdx (G.fuseData).dim (G.g a)) (Fin (R.letterDim a)) L.K :=
  fun y x => X.iso a (cast (congrArg (WordIdx R.letterDim) (G.hg a)) (((G.fuseData).idx (G.g a)).symm y)) x

theorem appendEquiv_cast_both {n : ℕ} {d : Fin n → ℕ} {A B A' B' : List (Fin n)} (hA : A = A') (hB : B = B')
    (z : WordIdx d (A ++ B)) :
    appendEquiv d A' B' (cast (congrArg (WordIdx d) (congrArg₂ (· ++ ·) hA hB)) z) =
      (cast (congrArg (WordIdx d) hA) (appendEquiv d A B z).1, cast (congrArg (WordIdx d) hB) (appendEquiv d A B z).2) := by
  subst hA hB; rfl

/-- **The expansion map of a word, read on fused letters**, is the expansion map of `X`. -/
theorem wordIso_fused : ∀ (u : List (Fin R.letters)) (z : WordIdx (G.fuseData).dim (LegsX.flatWord G.g u))
    (x : WordIdx R.letterDim u),
    LegsX.wordIso (G.fuseData).dim R.letterDim G.g (G.isoF) u z x =
      X.wordMap u (cast (congrArg (WordIdx R.letterDim) (G.flat_group u))
        (((G.fuseData).idx (LegsX.flatWord G.g u)).symm z)) x
  | [], z, x => rfl
  | a :: u, z, ⟨xa, xu⟩ => by
    have hidx := (G.fuseData).idx_append (G.g a) (LegsX.flatWord G.g u) z
    have hfst : (appendEquiv R.letterDim (flatWords G.fw (G.g a)) (flatWords G.fw (LegsX.flatWord G.g u))
        (cast (congrArg (WordIdx R.letterDim) (flatWords_append G.fw (G.g a) (LegsX.flatWord G.g u)))
          (((G.fuseData).idx (G.g a ++ LegsX.flatWord G.g u)).symm z))).1 =
        ((G.fuseData).idx (G.g a)).symm
          (appendEquiv (G.fuseData).dim (G.g a) (LegsX.flatWord G.g u) z).1 := congrArg Prod.fst hidx
    have hsnd : (appendEquiv R.letterDim (flatWords G.fw (G.g a)) (flatWords G.fw (LegsX.flatWord G.g u))
        (cast (congrArg (WordIdx R.letterDim) (flatWords_append G.fw (G.g a) (LegsX.flatWord G.g u)))
          (((G.fuseData).idx (G.g a ++ LegsX.flatWord G.g u)).symm z))).2 =
        ((G.fuseData).idx (LegsX.flatWord G.g u)).symm
          (appendEquiv (G.fuseData).dim (G.g a) (LegsX.flatWord G.g u) z).2 := congrArg Prod.snd hidx
    have h3 := appendEquiv_cast_both (d := R.letterDim) (G.hg a) (G.flat_group u)
      (cast (congrArg (WordIdx R.letterDim) (flatWords_append G.fw (G.g a) (LegsX.flatWord G.g u)))
        (((G.fuseData).idx (G.g a ++ LegsX.flatWord G.g u)).symm z))
    have e : (cast (congrArg (WordIdx R.letterDim) (G.flat_group (a :: u)))
        (((G.fuseData).idx (LegsX.flatWord G.g (a :: u))).symm z) :
          WordIdx R.letterDim (X.word a ++ Legs.flatWord X.word u)) =
        cast (congrArg (WordIdx R.letterDim) (congrArg₂ (· ++ ·) (G.hg a) (G.flat_group u)))
          (cast (congrArg (WordIdx R.letterDim) (flatWords_append G.fw (G.g a) (LegsX.flatWord G.g u)))
            (((G.fuseData).idx (G.g a ++ LegsX.flatWord G.g u)).symm z)) :=
      eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)
    have key := congrArg (fun Z : WordIdx R.letterDim (X.word a ++ Legs.flatWord X.word u) =>
      X.iso a (appendEquiv R.letterDim (X.word a) (Legs.flatWord X.word u) Z).1 xa *
        X.wordMap u (appendEquiv R.letterDim (X.word a) (Legs.flatWord X.word u) Z).2 xu) e
    simp only [h3, hfst, hsnd] at key
    show G.isoF a (appendEquiv (G.fuseData).dim (G.g a) (LegsX.flatWord G.g u) z).1 xa *
        LegsX.wordIso (G.fuseData).dim R.letterDim G.g (G.isoF) u
          (appendEquiv (G.fuseData).dim (G.g a) (LegsX.flatWord G.g u) z).2 xu = _
    erw [wordIso_fused u]
    exact key.symm


/-- The index of the first-copy coupon of a coupon of the signature of `R` in the signature of the datum with the
rotations of the fused datum. -/
def fusedIdx (k : Fin R.signature.coupons) :
    Fin ((G.fused).bendDatum (G.fused_dual_dual)).signature.coupons :=
  ⟨k.val, by
    show k.val < R.signature.coupons + R.signature.coupons + (R.signature.coupons + R.signature.coupons) + G.n + G.n
    omega⟩

theorem fusedIdx_lt (k : Fin R.signature.coupons) :
    (G.fusedIdx k).val < ((G.fused).bendDatum (G.fused_dual_dual)).coupons := by
  show k.val < R.signature.coupons + R.signature.coupons + (R.signature.coupons + R.signature.coupons)
  omega

theorem fused_couponIn (k : Fin R.signature.coupons) :
    ((G.fused).bendDatum (G.fused_dual_dual)).couponIn ⟨k.val, G.fusedIdx_lt k⟩ =
      LegsX.flatWord G.g (R.signature.input k) := by
  have h1 : k.val < (G.fused).coupons := expandAdj_lt X k
  simp only [bendDatum, h1, dite_true]
  show (G.fuseData).couponIn ⟨k.val, h1⟩ = _
  simp [fuseData, k.2]

theorem fused_couponOut (k : Fin R.signature.coupons) :
    ((G.fused).bendDatum (G.fused_dual_dual)).couponOut ⟨k.val, G.fusedIdx_lt k⟩ =
      LegsX.flatWord G.g (R.signature.output k) := by
  have h1 : k.val < (G.fused).coupons := expandAdj_lt X k
  simp only [bendDatum, h1, dite_true]
  show (G.fuseData).couponOut ⟨k.val, h1⟩ = _
  simp [fuseData, k.2]

/-- **The expansion of the signature of `R` into that of the datum with the rotations of the fused datum.** -/
def fusedSig : LegsX.ExpandSig R.signature ((G.fused).bendDatum (G.fused_dual_dual)).signature G.g where
  emb := G.fusedIdx
  emb_input k := (signature_input_lt (G.fusedIdx k) (G.fusedIdx_lt k)).trans (G.fused_couponIn k)
  emb_output k := (signature_output_lt (G.fusedIdx k) (G.fusedIdx_lt k)).trans (G.fused_couponOut k)

theorem isoF_isometric (hX : X.Isometric) (a : Fin R.letters) :
    (G.isoF a)ᵀ.map R.conj * G.isoF a = 1 := by
  have h := hX a
  ext x x'
  have hx := congrFun (congrFun h x) x'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, RecordDatum.adj] at hx ⊢
  rw [← hx]
  exact Fintype.sum_equiv (((G.fuseData).idx (G.g a)).symm.trans
    (Equiv.cast (congrArg (WordIdx R.letterDim) (G.hg a)))) _ _ fun _ => rfl

/-- The coupon of the fused datum at the image of `k`: the expanded coupon read on the fused coordinates. -/
theorem fused_signatureMat (k : Fin R.signature.coupons)
    (y : WordIdx ((G.fused).bendDatum (G.fused_dual_dual)).letterDim
      (((G.fused).bendDatum (G.fused_dual_dual)).signature.output (G.fusedSig.emb k)))
    (x : WordIdx ((G.fused).bendDatum (G.fused_dual_dual)).letterDim
      (((G.fused).bendDatum (G.fused_dual_dual)).signature.input (G.fusedSig.emb k))) :
    ((G.fused).bendDatum (G.fused_dual_dual)).signatureMat (G.fusedSig.emb k) y x =
      (LegsX.wordIso (G.fuseData).dim R.letterDim G.g (G.isoF) (R.signature.output k) *
          R.signatureMat k *
          (LegsX.wordIso (G.fuseData).dim R.letterDim G.g (G.isoF) (R.signature.input k))ᵀ.map R.conj)
        (cast (congrArg (WordIdx (G.fuseData).dim) (G.fusedSig.emb_output k)) y)
        (cast (congrArg (WordIdx (G.fuseData).dim) (G.fusedSig.emb_input k)) x) := by
  have h1 : k.val < (G.fused).coupons := expandAdj_lt X k
  refine (signatureMat_lt_apply (R := (G.fused).bendDatum (G.fused_dual_dual))
    (G.fusedIdx k) (G.fusedIdx_lt k) y x).trans ?_
  refine (entry_of_heq ((G.fused).bendDatum_coupon_heq_lt (G.fused_dual_dual)
    ⟨k.val, G.fusedIdx_lt k⟩ h1) (congrArg (WordIdx (G.fuseData).dim) (by simp [bendDatum, h1]))
    (congrArg (WordIdx (G.fuseData).dim) (by simp [bendDatum, h1])) _ _).trans ?_
  change (R.expandAdj X).coupon ⟨k.val, h1⟩ ((G.fuseData).couponOutIdx ⟨k.val, h1⟩ _)
    ((G.fuseData).couponInIdx ⟨k.val, h1⟩ _) = _
  rw [entry_of_heq (expandAdj_coupon_heq X k) (congrArg (WordIdx R.letterDim) (expandAdj_couponOut X k))
    (congrArg (WordIdx R.letterDim) (expandAdj_couponIn X k))]
  have hR : ∀ Yv Xv, (LegsX.wordIso (G.fuseData).dim R.letterDim G.g (G.isoF) (R.signature.output k) *
      R.signatureMat k *
      (LegsX.wordIso (G.fuseData).dim R.letterDim G.g (G.isoF) (R.signature.input k))ᵀ.map R.conj)
        Yv Xv =
      X.couponMat k (cast (congrArg (WordIdx R.letterDim) (G.flat_group _))
          (((G.fuseData).idx (LegsX.flatWord G.g (R.signature.output k))).symm Yv))
        (cast (congrArg (WordIdx R.letterDim) (G.flat_group _))
          (((G.fuseData).idx (LegsX.flatWord G.g (R.signature.input k))).symm Xv)) := by
    intro Yv Xv
    simp only [LegExpansion.couponMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, G.wordIso_fused]
    rfl
  rw [hR]
  have idx_heq : ∀ {W W' : List (Fin G.n)} (_ : W = W') {a : WordIdx (G.fuseData).dim W}
      {b : WordIdx (G.fuseData).dim W'}, HEq a b →
        HEq (((G.fuseData).idx W).symm a) (((G.fuseData).idx W').symm b) := by
    intro W W' h a b hab; subst h; cases hab; rfl
  have hWo : (G.fuseData).couponOut ⟨k.val, h1⟩ = LegsX.flatWord G.g (R.signature.output k) := by
    simp [fuseData, k.2]
  have hWi : (G.fuseData).couponIn ⟨k.val, h1⟩ = LegsX.flatWord G.g (R.signature.input k) := by
    simp [fuseData, k.2]
  congr 1
  · refine eq_of_heq ((cast_heq _ _).trans ?_)
    refine (cast_heq _ _).trans ?_
    refine HEq.trans (idx_heq hWo ?_) (cast_heq _ _).symm
    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
  · refine eq_of_heq ((cast_heq _ _).trans ?_)
    refine (cast_heq _ _).trans ?_
    refine HEq.trans (idx_heq hWi ?_) (cast_heq _ _).symm
    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)

/-- **The leg expansion followed by the fusion, as a leg expansion into the fused datum with rotations**
(Lemma 15.17). -/
def legMapTo (hX : X.Isometric) (hword : ∀ a, G.g a ≠ []) :
    R.LegMapTo ((G.fused).bendDatum (G.fused_dual_dual)) where
  word := G.g
  iso := G.isoF
  sig := G.fusedSig
  isometric := G.isoF_isometric hX
  coupon_eq := G.fused_signatureMat
  emb_val _ := rfl
  word_ne_nil := hword

end Grouping

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
