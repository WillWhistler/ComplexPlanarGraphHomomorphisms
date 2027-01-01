module

public import SymPlGH.Evaluation.Odd.Record.Legs.PairsDual
public import SymPlGH.Evaluation.Odd.Record.ChargedInputs

/-!
# The leg-expanded charged datum

See Section 15.

For the data `X : ResolvedChargedData` of the odd record on a resolved frame, the leg expansion of the letters `l(s, d)`
by their degrees into words of pairs `V^v V = l(s, e) l(s, −e)` (`e = 1` on the shore `true`, `e = −1` on the shore
`false`; `ExpansionTable.pairsExpansion` at the expansion table `X.table`, with the seeds of `X` read in the record
field) is isometric (`ResolvedChargedData.legExpansion_isometric`): the seeds are unit vectors. A letter and its dual
are expanded into the same word (`legExpansion_word_dual`), and the expansion of the dual letter is the genuine dual of
the expansion of the letter (`legExpansion_genuineDual`): the nested cap of the word on the two expansion maps is the
cap of the letter.
The leg-expanded datum `X.expanded` is the datum with the rotations of the charged datum (`bendDatum`, the datum of the
record compilation) with every coupon conjugated by the expansion maps, in both copies; its snake identities and
standard bends are those of the charged datum.

On a slot resolution of a code family (`ChargedInputData`) these are the statements at the data on its resolved frame
(`ChargedInputData.toResolved`), and the laws of the leg-expanded datum are those of the charged datum
(`ChargedInputData.expanded_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Record.Legs
open SymPlGH.Evaluation.Odd.Record.ChargedFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted

namespace Charged

/-- The letters `l(s, e)` and `l(s, −e)` of the pair of the shore `s` are kept. -/
theorem isKeptD_pairDeg (N : ℕ) [NeZero N] (s : Bool) :
    IsKeptD N (dletter N s (ExpansionTable.pairDeg N s)) := by
  cases s
  · exact isKeptD_negOne N false
  · exact isKeptD_one N true

theorem isKeptD_pairDegV (N : ℕ) [NeZero N] (s : Bool) :
    IsKeptD N (dletter N s (ExpansionTable.pairDegV N s)) := by
  cases s
  · exact isKeptD_one N false
  · exact isKeptD_negOne N true

end Charged

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

namespace ResolvedChargedData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- The involution of the duality of the charged datum read in `L`. -/
theorem base_dual_dual : ∀ a, X.base.dual (X.base.dual a) = a :=
  chargedResolvedLift_dual_dual period _ _ X.fields X.block X.invRoot X.seed letterSort Fr Lt lrd X.h X.e X.L X.f
    X.conj

/-- The seeds of the leg expansion read in the record field. -/
def seedL (s : Bool) (y : Fin qP) : X.L.K := X.f (X.seed s y)

/-- The seeds are entries of the charged datum (entries of the leg coupon `v ↦ σ ⊗ v`). -/
theorem seed_mem (s : Bool) (y : Fin qP) : X.seed s y ∈ X.complexData.entries := by
  classical
  have key : ∀ (c : ChargedCoupon period (recordPresentation D X.ι)) (k' : Fin X.complexData.coupons)
      (hc : (chargedCouponEquiv period (recordPresentation D X.ι)).symm k' = c)
      (p : WordIdx X.complexData.letterDim (outWord period (recordPresentation D X.ι) c))
      (r : WordIdx X.complexData.letterDim (inWord period (recordPresentation D X.ι) (recordPalette D period X.ι) c)),
      couponMat period (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block X.invRoot X.seed
        c p r ∈ X.complexData.entries := by
    intro c k' hc p r
    subst hc
    exact X.complexData.coupon_mem k' p r
  have hq : 0 < qP := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ y)
  have h := key ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))⟩
    (chargedCouponEquiv period (recordPresentation D X.ι) ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))⟩)
    (Equiv.symm_apply_apply _ _) (y, (⟨0, hq⟩, ())) (⟨0, hq⟩, ())
  convert h using 1
  change X.seed s y = X.seed s y * if (⟨0, hq⟩ : Fin qP) = ⟨0, hq⟩ then 1 else 0
  simp

/-- **The seeds read in the record field are unit vectors** for the adjoint of the datum. -/
theorem seedL_norm (s : Bool) : ∑ w, X.base.conj (X.seedL s w) * X.seedL s w = 1 := by
  apply X.L.complexEmbedding.injective
  rw [map_sum, map_one]
  have h := X.norm s
  rw [← h]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul]
  change X.L.complexEmbedding (X.conj (X.f (X.seed s w))) * X.L.complexEmbedding (X.f (X.seed s w)) = _
  rw [X.hconj, X.hf _ (X.seed_mem s w)]

/-- **The leg expansion of the charged letters into words of pairs** (Lemma 15.17). -/
def legExpansion : X.base.LegExpansion :=
  ExpansionTable.pairsExpansion X.table (Charged.dletterEquiv period)
    (fun a => Charged.dletter_dletterEquiv period a) X.seedL

/-- **The leg expansion is isometric** (Lemma 15.17: `ι^* ι = I`). -/
theorem legExpansion_isometric : X.legExpansion.Isometric :=
  ExpansionTable.pairsExpansion_isometric X.table _ _ X.seedL X.hconj X.seedL_norm

/-- **A letter and its dual are expanded into the same word**, the reversed dual word of the expansion of the
letter. -/
theorem legExpansion_word_dual (a : Fin (Charged.dLetters period)) :
    X.legExpansion.word (X.base.dual a) = X.base.revDual (X.legExpansion.word a) :=
  ExpansionTable.pairsExpansion_word_dual X.table _ _ X.seedL (fun a => by
    show Charged.dletterEquiv period (Charged.ddual period a) = _
    unfold Charged.ddual
    rw [Charged.dletterEquiv_dletter]) a

/-- **The expansion of the dual letter is the genuine dual of the expansion** (Lemma 15.17): the nested cap of the
word of a letter, read on the expansion maps of the dual letter and of the letter, is the cap of the letter. -/
theorem legExpansion_genuineDual (a : Fin (Charged.dLetters period)) (x' : Fin (X.base.letterDim (X.base.dual a)))
    (x : Fin (X.base.letterDim a)) :
    ∑ u, ∑ v, X.base.capMat (X.legExpansion.word a) u v *
        X.legExpansion.iso (X.base.dual a)
          (cast (congrArg (WordIdx X.base.letterDim) (X.legExpansion_word_dual a).symm) u) x' *
        X.legExpansion.iso a v x =
      X.base.cap a () (x', (x, ())) :=
  ExpansionTable.genuineDual_pairsExpansion X.table _ _ X.seedL X.table_laws (fun a => by
    show Charged.dletterEquiv period (Charged.ddual period a) = _
    unfold Charged.ddual
    rw [Charged.dletterEquiv_dletter]) X.seedL_norm a x' x

/-- A leg expansion of the charged datum, as one of its datum with rotations (same letters). -/
def bendExpansion (Y : X.base.LegExpansion) : (X.base.bendDatum X.base_dual_dual).LegExpansion :=
  ⟨Y.word, Y.iso⟩

theorem bendExpansion_isometric {Y : X.base.LegExpansion} (hY : Y.Isometric) :
    (X.bendExpansion Y).Isometric := hY

/-- **The leg-expanded charged datum** (Lemma 15.17): the datum with the rotations of the charged datum, every
coupon, cup and cap conjugated by the expansion maps, in both copies: the expansion of a letter of positive degree is
the genuine dual of that of its dual, so the expansion is its own reflection. -/
abbrev expanded : RecordDatum X.L :=
  (X.base.bendDatum X.base_dual_dual).expand (X.bendExpansion X.legExpansion) (X.bendExpansion X.legExpansion)

end ResolvedChargedData

namespace ChargedInputData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)

/-- The involution of the duality of the charged datum read in `L`. -/
theorem base_dual_dual : ∀ a, X.base.dual (X.base.dual a) = a := X.toResolved.base_dual_dual

/-- The seeds of the leg expansion read in the record field. -/
abbrev seedL (s : Bool) (y : Fin qP) : X.L.K := X.toResolved.seedL s y

theorem seed_mem (s : Bool) (y : Fin qP) : X.seed s y ∈ X.complexData.entries := X.toResolved.seed_mem s y

theorem seedL_norm (s : Bool) : ∑ w, X.base.conj (X.seedL s w) * X.seedL s w = 1 := X.toResolved.seedL_norm s

/-- **The leg expansion of the charged letters into words of pairs** (Lemma 15.17). -/
abbrev legExpansion : X.base.LegExpansion := X.toResolved.legExpansion

theorem legExpansion_isometric : X.legExpansion.Isometric := X.toResolved.legExpansion_isometric

theorem legExpansion_word_dual (a : Fin (Charged.dLetters period)) :
    X.legExpansion.word (X.base.dual a) = X.base.revDual (X.legExpansion.word a) :=
  X.toResolved.legExpansion_word_dual a

theorem legExpansion_genuineDual (a : Fin (Charged.dLetters period)) (x' : Fin (X.base.letterDim (X.base.dual a)))
    (x : Fin (X.base.letterDim a)) :
    ∑ u, ∑ v, X.base.capMat (X.legExpansion.word a) u v *
        X.legExpansion.iso (X.base.dual a)
          (cast (congrArg (WordIdx X.base.letterDim) (X.legExpansion_word_dual a).symm) u) x' *
        X.legExpansion.iso a v x =
      X.base.cap a () (x', (x, ())) :=
  X.toResolved.legExpansion_genuineDual a x' x

/-- A leg expansion of the charged datum, as one of its datum with rotations (same letters). -/
abbrev bendExpansion (Y : X.base.LegExpansion) : (X.base.bendDatum X.base_dual_dual).LegExpansion :=
  X.toResolved.bendExpansion Y

theorem bendExpansion_isometric {Y : X.base.LegExpansion} (hY : Y.Isometric) :
    (X.bendExpansion Y).Isometric := hY

/-- **The leg-expanded charged datum** (Lemma 15.17). -/
abbrev expanded : RecordDatum X.L := X.toResolved.expanded

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
