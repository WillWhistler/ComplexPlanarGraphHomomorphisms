module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotModulus

/-!
# Slot data from the refined blocks

See Section 15.

Every block spinor, read through the site split, is a scalar times a Koszul-signed product of
spinor records on the factor word of the block (`BlockOut`). The records of all blocks form one
complex spinor list, and the slot data follow (`slotData_of_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)

/-- One spinor of a refined block: its slot types, its coordinates and its positions in the factor
word of the block. -/
structure SpinRec (S' : SiteAlphabet) where
  sites : List (Fin S'.types)
  coeff : List ℕ → ℂ
  pos : List ℕ

variable {S' : SiteAlphabet}

/-- The three shapes of a refined spinor: zero on valid lists, a pair spinor on two paired slot
types, or a spinor on non-paired slot types with the modulus property for the group bases `G`. -/
def RecShape (paired : Fin S'.types → Bool)
    (G : (f : Fin S'.types) → paired f = false → GroupBasis S' f) (r : SpinRec S') : Prop :=
  (∀ ℓ ∈ indexLists S' r.sites, r.coeff ℓ = 0) ∨
  (∃ f f', r.sites = [f, f'] ∧ paired f = true ∧ paired f' = true) ∨
  ∃ hlab : ∀ f ∈ r.sites, paired f = false,
    ∀ g : (p : Fin r.sites.length) → (G r.sites[p] (hlab _ (List.getElem_mem p.isLt))).D,
      ModulusZeroOrNorm (fun a : SpinIdx S' r.sites => r.coeff (idxList a))
        (List.ofFn fun p => embedAt r.sites p
          ((G r.sites[p] (hlab _ (List.getElem_mem p.isLt))).u (g p))).prod

/-- An admissible spinor record on a factor word. -/
structure RecGood (paired : Fin S'.types → Bool)
    (G : (f : Fin S'.types) → paired f = false → GroupBasis S' f) (word : List (Fin S'.types))
    (r : SpinRec S') : Prop where
  coeff_alg : ∀ ℓ ∈ indexLists S' r.sites, IsAlgebraic ℚ (r.coeff ℓ)
  coeff_zero : ∀ ℓ, ℓ ∉ indexLists S' r.sites → r.coeff ℓ = 0
  homogeneous : ∀ ℓ ℓ', Doubling.ValidLetters r.sites ℓ → Doubling.ValidLetters r.sites ℓ' →
    r.coeff ℓ ≠ 0 → r.coeff ℓ' ≠ 0 →
    (letterParities S' r.sites ℓ).sum = (letterParities S' r.sites ℓ').sum
  fit : r.pos.map (fun p => word[p]?) = r.sites.map some
  shape : RecShape paired G r

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t}

/-- **The refined data of one block**: spinor records covering the factor word of the block, and a
scalar, carrying the block spinor to the Koszul-signed product of the records. -/
structure BlockOut (spinors : SpinorList L S) (Z : SiteSplit C F) (paired : Fin Z.S'.types → Bool)
    (G : (f : Fin Z.S'.types) → paired f = false → GroupBasis Z.S' f) (k : Fin spinors.size) where
  recs : List (SpinRec Z.S')
  scalar : ℂ
  scalar_alg : IsAlgebraic ℚ scalar
  good : ∀ r ∈ recs, RecGood paired G (Z.refinement.factorWord (spinors.sites k)) r
  nodup : (recs.flatMap SpinRec.pos).Nodup
  cover : ∀ p, p ∈ recs.flatMap SpinRec.pos ↔ p < (Z.refinement.factorWord (spinors.sites k)).length
  law : ∀ x : Assignment (Z.refinement.factorWord (spinors.sites k)),
    ∑ ℓ ∈ indexLists S (spinors.sites k),
        L.complexEmbedding (spinors.coeff k ℓ) *
          Z.refinement.transport (spinors.sites k) ℓ (List.ofFn fun i => (x i).val) =
      scalar * (sgn ℂ (koszulExponent x (recs.flatMap SpinRec.pos)) *
        (recs.map fun r => r.coeff (r.pos.map (letterAt x))).prod)

/-- The positions of the blocks built from a list are its flat-mapped positions. -/
theorem positions_ofFn {m : ℕ} {α : Type} (l : List α) (idx : Fin l.length → Fin m)
    (pos : α → List ℕ) :
    positions (List.ofFn fun i : Fin l.length => (idx i, pos l[i])) = l.flatMap pos := by
  rw [positions, List.flatMap_def, List.map_ofFn, List.flatMap_def]
  congr 1
  exact List.ofFn_getElem_eq_map l pos

/-- **Slot data from refined blocks.** -/
theorem slotData_of_blocks (spinors : SpinorList L S) (Z : SiteSplit C F)
    (paired : Fin Z.S'.types → Bool)
    (G : (f : Fin Z.S'.types) → paired f = false → GroupBasis Z.S' f)
    (B : ∀ k, BlockOut spinors Z paired G k) : Nonempty (SlotData spinors Z) := by
  classical
  let n : Fin spinors.size → ℕ := fun k => (B k).recs.length
  let e : (Σ k, Fin (n k)) ≃ Fin (∑ k, n k) := finSigmaFinEquiv
  let R : (Σ k, Fin (n k)) → SpinRec Z.S' := fun x => (B x.1).recs[x.2]
  have hgood : ∀ x, RecGood paired G (Z.refinement.factorWord (spinors.sites x.1)) (R x) :=
    fun x => (B x.1).good _ (List.getElem_mem _)
  have hR : ∀ k (i : Fin (n k)), R (e.symm (e ⟨k, i⟩)) = (B k).recs[i] := fun k i => by
    rw [Equiv.symm_apply_apply]
  let sp : CSpinors Z.S' := ⟨∑ k, n k, fun j => (R (e.symm j)).sites, fun j => (R (e.symm j)).coeff⟩
  have hsites : ∀ k (i : Fin (n k)), sp.sites (e ⟨k, i⟩) = (B k).recs[i].sites := fun k i =>
    congrArg SpinRec.sites (hR k i)
  have hcoeff : ∀ k (i : Fin (n k)), sp.coeff (e ⟨k, i⟩) = (B k).recs[i].coeff := fun k i =>
    congrArg SpinRec.coeff (hR k i)
  let blocks : Fin spinors.size → List (Block sp.size) := fun k =>
    List.ofFn fun i : Fin (n k) => (e ⟨k, i⟩, (B k).recs[i].pos)
  have hpos : ∀ k, positions (blocks k) = (B k).recs.flatMap SpinRec.pos := fun k =>
    positions_ofFn (B k).recs (fun i => e ⟨k, i⟩) SpinRec.pos
  refine ⟨{
    sp := sp
    paired := paired
    G := G
    coeff_alg := fun j => (hgood (e.symm j)).coeff_alg
    coeff_zero := fun j => (hgood (e.symm j)).coeff_zero
    homogeneous := fun j => (hgood (e.symm j)).homogeneous
    blocks := blocks
    scalar := fun k => (B k).scalar
    scalar_alg := fun k => (B k).scalar_alg
    cover := fun k => ?_
    law := fun k x => ?_
    shape := fun j => (hgood (e.symm j)).shape }⟩
  · refine ⟨by rw [hpos]; exact (B k).nodup, ?_, fun p => by rw [hpos]; exact (B k).cover p⟩
    intro block hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    simp only
    rw [hsites]
    exact ((B k).good _ (List.getElem_mem _)).fit
  · rw [(B k).law x]
    unfold cProductValue
    rw [hpos]
    congr 2
    simp only [blocks, List.map_ofFn]
    rw [← List.ofFn_getElem_eq_map]
    congr 1
    apply List.ofFn_inj.mpr
    funext i
    simp only [Function.comp_apply]
    rw [hcoeff]
    rfl

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
