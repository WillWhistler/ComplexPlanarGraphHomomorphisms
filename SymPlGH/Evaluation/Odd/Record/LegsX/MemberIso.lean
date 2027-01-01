module

public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberPalette
public import SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs
public import SymPlGH.Evaluation.Odd.Record.Legs.Charged

/-!
# The expansion maps at a support pair are palette maps

Lemma 15.17 and Theorem 15.22.

Charged input data at a support pair (`ResolvedChargedData.SupportRecord`; on a slot resolution
`ChargedInputData.SupportRecord`, at the data on its resolved frame) carry the seeds of the pair, the fields and the
block of the record presentation and the inverse root `1`: the charged inputs of a support pair over the outer codes
(`ChargedSupportInputs.supportRecord`) and those over the extended family of `NewCodes.exists_fusedRecord` are such.
For them, the expansion map of every letter of the datum, read in the complex numbers, is the composite of the signed
coordinate coproducts and the seeds of the pair in the order of the pair of its shore (`legsMat_mul_copyMat`), hence a
palette map on the words of letters (`pm_iso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame SymPlGH.Evaluation.Odd.Record.LegsX
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

variable {σS : Type} [Fintype σS] [DecidableEq σS] {slotsS : σS → ℕ} {kS : ℕ}
  {FrS : SymPlGH.Evaluation.Frames.ResolvedFrame (SymPlGH.Evaluation.Frames.SlotPerm slotsS) kS}
  {LtS : SymPlGH.Evaluation.Frames.ResolvedLetters FrS (2 * period) (fun _ => qP)} {lsS : Fin (2 * period) → σS}
  {lrdS : (a : Fin (2 * period)) → Fin (slotsS (lsS a)) → Matrix (Fin kS × Fin qP) (Fin kS × Fin qP) ℂ}

/-- **Charged inputs at a support pair** (Section 15): the seeds of the pair, the fields and the block of the
record presentation, and the inverse root `1`, as the charged inputs of a support pair and `NewCodes.exists_fusedRecord`
give them. -/
structure ResolvedChargedData.SupportRecord (XS : ResolvedChargedData D period FrS LtS lsS lrdS)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) : Prop where
  seed_eq : XS.seed = supportSeed D period pair
  fields_eq : XS.fields = recordFields D XS.ι
  block_eq : XS.block = recordBlock D
  invRoot_eq : XS.invRoot = (1 : ℂ)⁻¹

section Copy

variable {σC : Type} [Fintype σC] [DecidableEq σC] {FC : SymPlGH.Evaluation.Frames.CodeFamily σC} {nC : ℕ}
  {sortC : Fin (nC + 2) → σC} {kC : ℕ} {RC : FC.SlotResolution sortC kC} {VC WC : ℕ → FC.Carrier (Fin qP)}
  {lsC : Fin (2 * period) → σC} {rdC : ∀ a, FC.Reader (chargedCarrier period VC WC a) (lsC a)}

/-- **Charged inputs at a support pair** on a slot resolution of a code family: the data on its resolved frame are
charged inputs at the pair. -/
abbrev ChargedInputData.SupportRecord (XS : ChargedInputData D period RC VC WC lsC rdC)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) : Prop :=
  XS.toResolved.SupportRecord pair

end Copy

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)
local notation "PMc" => PM Rl period hLo hRo (frameEmb D)

namespace LegsX

/-- The map `x ↦ ⊗ (σ on l(s, 1), e_x on l(s, −1))` into the word of `m` pairs of the shore `s`, in complex
coordinates. -/
abbrev seedMap (σ : Fin qP → ℂ) (s : Bool) (m : ℕ) :
    Matrix (WordIdx dq (Legs.pairs (l period s (ExpansionTable.pairDeg period s))
      (l period s (ExpansionTable.pairDegV period s)) m)) (Fin qP) ℂ :=
  Legs.pairsMap (dim := dq) (l period s (ExpansionTable.pairDeg period s))
    (l period s (ExpansionTable.pairDegV period s))
    (fun x y z => legInAtMat σ s x y z) m

theorem legsMat_mul_copyMat (σ : Fin qP → ℂ) (s : Bool) (d : Degree period) :
    ∀ (m : ℕ) (y : WordIdx dq (Legs.pairs (l period s (ExpansionTable.pairDeg period s))
      (l period s (ExpansionTable.pairDegV period s)) m)) (x : Fin qP),
      ∑ z, legsMat σ s m y z * copyMat s Degree.negOne d m z (x, ()) = seedMap σ s m y x
  | 0, _, _ => by simp [legsMat, copyMat, Legs.pairsMap]
  | m + 1, ⟨y₁, y₂, y⟩, x => by
    change ∑ z : Fin qP × WordIdx dq (List.replicate m (l period s Degree.negOne)),
      (legInAtMat σ s z.1 y₁ y₂ * legsMat σ s m y z.2) *
        ((if z.1 = x then 1 else 0) * copyMat s Degree.negOne d m z.2 (x, ())) =
      legInAtMat σ s x y₁ y₂ * seedMap σ s m y x
    rw [← legsMat_mul_copyMat σ s d m y x, Fintype.sum_prod_type,
      Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring

/-- The map `x ↦ ⊗ (e_x on l(s, 1), σ̄ on l(s, −1))` into the word of `m` pairs of the shore `s`, in complex
coordinates. -/
abbrev seedMapRefl (σ : Fin qP → ℂ) (s : Bool) (m : ℕ) :
    Matrix (WordIdx dq (Legs.pairs (l period s (ExpansionTable.pairDeg period s))
      (l period s (ExpansionTable.pairDegV period s)) m)) (Fin qP) ℂ :=
  Legs.pairsMap (dim := dq) (l period s (ExpansionTable.pairDeg period s))
    (l period s (ExpansionTable.pairDegV period s))
    (fun x y z => legInReflAtMat σ s x y z) m

theorem legsReflMat_mul_copyMat (σ : Fin qP → ℂ) (s : Bool) (d : Degree period) :
    ∀ (m : ℕ) (y : WordIdx dq (Legs.pairs (l period s (ExpansionTable.pairDeg period s))
      (l period s (ExpansionTable.pairDegV period s)) m)) (x : Fin qP),
      ∑ z, legsReflMat σ s m y z * copyMat s Degree.one d m z (x, ()) = seedMapRefl σ s m y x
  | 0, _, _ => by simp [legsReflMat, copyMat, Legs.pairsMap]
  | m + 1, ⟨y₁, y₂, y⟩, x => by
    change ∑ z : Fin qP × WordIdx dq (List.replicate m (l period s Degree.one)),
      (legInReflAtMat σ s z.1 y₁ y₂ * legsReflMat σ s m y z.2) *
        ((if z.1 = x then 1 else 0) * copyMat s Degree.one d m z.2 (x, ())) =
      legInReflAtMat σ s x y₁ y₂ * seedMapRefl σ s m y x
    rw [← legsReflMat_mul_copyMat σ s d m y x, Fintype.sum_prod_type,
      Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring

theorem map_pairsMap {n : ℕ} {dim : Fin n → ℕ} {K : Type} [CommRing K] (φ : K →+* ℂ) (b c : Fin n)
    (f : Fin qP → Fin (dim b) → Fin (dim c) → K) :
    ∀ (m : ℕ) (y : WordIdx dim (Legs.pairs b c m)) (x : Fin qP),
      φ (Legs.pairsMap b c f m y x) = Legs.pairsMap b c (fun x y z => φ (f x y z)) m y x
  | 0, _, _ => by simp [Legs.pairsMap]
  | m + 1, y, x => by
    simp only [Legs.pairsMap, map_mul]
    rw [map_pairsMap φ b c f m]

/-- **The expansion map of a letter of the datum is a palette map** (Lemma 15.17): the composite of the signed
coordinate coproducts and the seeds of the pair, or their genuine duals for a positive degree. -/
theorem pm_iso (XS : ResolvedChargedData D period FrS LtS lsS lrdS) (hXS : XS.SupportRecord pair)
    (C : FramedCyclicPresentation D period) (a : Fin (Charged.dLetters period)) :
    PMc [a] (XS.legExpansion.word a)
      (Matrix.of fun y x => XS.L.complexEmbedding (XS.legExpansion.iso a y x.1)) := by
  have hseed : ∀ s y, XS.L.complexEmbedding (XS.seedL s y) = supportSeed D period pair s y := by
    intro s y
    rw [ResolvedChargedData.seedL, XS.hf _ (XS.seed_mem s y), hXS.seed_eq]
  refine pm_congr D period (u := [l period (Charged.dletterEquiv period a).1 (Charged.dletterEquiv period a).2])
    (congrArg (fun x => [x]) (Charged.dletter_dletterEquiv period a)) rfl ?_ _ HEq.rfl
  show PMc [l period (Charged.dletterEquiv period a).1 (Charged.dletterEquiv period a).2]
    (Legs.pairs (l period (Charged.dletterEquiv period a).1
        (ExpansionTable.pairDeg period (Charged.dletterEquiv period a).1))
      (l period (Charged.dletterEquiv period a).1
        (ExpansionTable.pairDegV period (Charged.dletterEquiv period a).1))
      (ExpansionTable.legCount (Charged.dletterEquiv period a).2))
    (Matrix.of fun y x => XS.L.complexEmbedding (Legs.pairsMap _ _
      (XS.table.pairFactorAt (Charged.dletterEquiv period a).2
        (XS.seedL (Charged.dletterEquiv period a).1) (Charged.dletterEquiv period a).1)
      (ExpansionTable.legCount (Charged.dletterEquiv period a).2) y (Fin.cast (by rfl) x.1)))
  generalize (Charged.dletterEquiv period a).1 = s
  generalize (Charged.dletterEquiv period a).2 = d
  have hcol : ∀ (e : Degree period) (w : Fin qP), XS.table.colour s e w = w := fun _ _ => Fin.ext rfl
  by_cases h0 : d.toInt = 0
  · have hM : ExpansionTable.legCount d = 1 := by simp [ExpansionTable.legCount, h0]
    have hc0 : d.charge = 0 := by rw [Degree.charge_eq_toInt, h0, Int.cast_zero]
    have hch : d.charge = (ExpansionTable.pairDeg period s).charge + (ExpansionTable.pairDegV period s).charge := by
      rw [hc0]
      cases s
      · simp [ExpansionTable.pairDeg, ExpansionTable.pairDegV, Degree.charge_one, Degree.charge_negOne]
      · simp [ExpansionTable.pairDeg, ExpansionTable.pairDegV, Degree.charge_one, Degree.charge_negOne]
    rw [hM]
    refine (pm_node D period pair C s (ExpansionTable.pairDeg period s) (ExpansionTable.pairDegV period s) d
      hch).of_eq ?_
    ext ⟨y₁, y₂, ⟨⟩⟩ ⟨x, ⟨⟩⟩
    have hlt : ¬ d.toInt < 0 := by omega
    show nodeMat qP (y₁, y₂, ()) (x, ()) = XS.L.complexEmbedding
      (XS.table.pairFactorAt d (XS.seedL s) s x y₁ y₂ * 1)
    rw [mul_one]
    have hs : ∀ p r, XS.L.complexEmbedding (ExpansionTable.pairColour XS.base d (XS.seedL s) x p r) =
        if p = x ∧ r = x then 1 else 0 := fun p r => by
      simp only [ExpansionTable.pairColour, h0, ↓reduceIte]
      split_ifs <;> simp_all
    simp only [ExpansionTable.pairFactorAt, hcol, nodeMat, Matrix.of_apply]
    cases s
    · simp only [ExpansionTable.shoreOrder, Bool.cond_false, hs, and_comm]
    · simp only [ExpansionTable.shoreOrder, Bool.cond_true, hs]
  obtain ⟨m, hm⟩ : ∃ m, d.toInt.natAbs = m + 1 :=
    ⟨d.toInt.natAbs - 1, by have := Int.natAbs_pos.mpr h0; omega⟩
  have hM : ExpansionTable.legCount d = m + 1 := by simp [ExpansionTable.legCount, h0, hm]
  rw [hM]
  by_cases hlt : d.toInt < 0
  · have hz : d.toInt = -((m + 1 : ℕ) : ℤ) := by
      have h1 : ((-d.toInt).natAbs : ℤ) = -d.toInt := Int.natAbs_of_nonneg (by omega)
      rw [Int.natAbs_neg, hm] at h1
      omega
    have hch : d.charge = ((m + 1 : ℕ) : ZMod period) * Degree.negOne.charge := by
      rw [Degree.charge_eq_toInt, hz, Degree.charge_negOne]
      push_cast
      ring
    refine ((pm_copy D period pair C s Degree.negOne m d hch).comp (pm_legs D period pair C s (m + 1))).of_eq ?_
    ext y ⟨x, ⟨⟩⟩
    show ∑ z, legsMat (supportSeed D period pair s) s (m + 1) y z * copyMat s Degree.negOne d (m + 1) z (x, ()) = _
    rw [legsMat_mul_copyMat]
    refine Eq.trans ?_ (map_pairsMap XS.L.complexEmbedding _ _ _ (m + 1) y _).symm
    show Legs.pairsMap (dim := dq) _ _ _ (m + 1) y x = Legs.pairsMap (dim := dq) _ _
      (fun x y z => XS.L.complexEmbedding (XS.table.pairFactorAt d (XS.seedL s) s x y z)) (m + 1) y x
    congr 1
    funext x' y' z'
    have hs : ∀ p r, XS.L.complexEmbedding (ExpansionTable.pairColour XS.base d (XS.seedL s) x' p r) =
        supportSeed D period pair s p * if r = x' then 1 else 0 := fun p r => by
      simp only [ExpansionTable.pairColour, hlt, ↓reduceIte, map_mul, hseed]
      split_ifs <;> simp
    simp only [ExpansionTable.pairFactorAt, hcol, legInAtMat]
    cases s
    · simp only [ExpansionTable.shoreOrder, Bool.cond_false, hs]
    · simp only [ExpansionTable.shoreOrder, Bool.cond_true, hs]
  · have hpos : 0 < d.toInt := by omega
    have hz : d.toInt = ((m + 1 : ℕ) : ℤ) := by
      have h1 : (d.toInt.natAbs : ℤ) = d.toInt := Int.natAbs_of_nonneg hpos.le
      rw [hm] at h1
      omega
    have hch : d.charge = ((m + 1 : ℕ) : ZMod period) * Degree.one.charge := by
      rw [Degree.charge_eq_toInt, hz, Degree.charge_one]
      push_cast
      ring
    refine ((pm_copy D period pair C s Degree.one m d hch).comp
      (pm_legsRefl D period pair C s (m + 1))).of_eq ?_
    ext y ⟨x, ⟨⟩⟩
    show ∑ z, legsReflMat (supportSeed D period pair s) s (m + 1) y z * copyMat s Degree.one d (m + 1) z (x, ()) = _
    rw [legsReflMat_mul_copyMat]
    refine Eq.trans ?_ (map_pairsMap XS.L.complexEmbedding _ _ _ (m + 1) y _).symm
    show Legs.pairsMap (dim := dq) _ _ _ (m + 1) y x = Legs.pairsMap (dim := dq) _ _
      (fun x y z => XS.L.complexEmbedding (XS.table.pairFactorAt d (XS.seedL s) s x y z)) (m + 1) y x
    congr 1
    funext x' y' z'
    have hs : ∀ p r, XS.L.complexEmbedding (ExpansionTable.pairColour XS.base d (XS.seedL s) x' p r) =
        star (supportSeed D period pair s r) * if p = x' then 1 else 0 := fun p r => by
      simp only [ExpansionTable.pairColour, hlt, h0, ↓reduceIte, map_mul]
      rw [XS.hconj, hseed, starRingEnd_apply]
      split_ifs <;> simp
    simp only [ExpansionTable.pairFactorAt, hcol, legInReflAtMat]
    cases s
    · simp only [ExpansionTable.shoreOrder, Bool.cond_false, hs]
    · simp only [ExpansionTable.shoreOrder, Bool.cond_true, hs]

end LegsX

end SymPlGH.Evaluation.Odd.Record
