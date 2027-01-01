module

public import SymPlGH.Evaluation.Odd.Detectors.PairCoordinatesExt
public import SymPlGH.Evaluation.Odd.Chains.FamWords

/-!
# Coordinates of the square of the probe at every shore of a family (Section 44)

Lemma 15.16 (`X` is the lift of `P_B B`, the range of the projection that `P_B`
induces on the corresponding word in `P`; the ranges of actual
orthogonal projections on words are objects) and Section 44 (the full chain at every old position on
each shore).

For the inputs of Lemma 15.16 at every cell of a support pair in the bimodules (`SupportPairFamPre`), on the chain datum of a
cell `c₀` in the words of the family, at any shore `k` of the family (the left shore at a right position, the mirror
shore at a left position), on the words with the projection letters (`ChainData.ext`):

* `PairCode.famWordCode`: coordinates of the two letters of the probe of the shore in the bimodules (`PairCode` at
  the probe of the shore) read in the words of the family, the actual matrices those whose map is a supported actual
  map of the words (`PairCode.FamBank`);
* `PairCode.famPowerCoordinates`: **coordinates of the square of the probe of the shore** (`ProbeCoordinates`,
  `n = 2`) on the chain datum of `c₀` with the projection letters: the maps are the descents of the maps of the two
  letters, and the actual projections split by their projection letters (`extSplit`);
  `PairCode.fam_product_coordinates`: they carry the COPY product to the product of the probe;
* `famExtDatum`, `famExtChains`, `famExtSides`: the chain datum of the cell `c₀` with the projection letters and the
  chains of all the shores of the family on it; `famCoordinates`, `fam_products`: the coordinates at every shore, as
  coordinates of these sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.ReadWords SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K}
  (F : SupportPairFamPre (bimMonoidalDagger (F := Fr)) allMaps)
  {L₀ : Type} {read₀ : L₀ → BimCat Fr} (act₀ : ActualClass (dagger read₀ (bimMonoidalDagger (F := Fr))))
  (rl : ∀ a, RangeLetterData act₀ (F.toShores.read a))
  (cup_actual : F.toShores.liftWire.cup ∈ (F.toShores.rangeAct act₀ rl).actual)
  (cap_actual : F.toShores.liftWire.cap ∈ (F.toShores.rangeAct act₀ rl).actual)
  (seed_actual : F.toShores.liftWire.seed ∈ (F.toShores.rangeAct act₀ rl).actual)
  (zL_actual : ∀ i, F.toShores.hmU (F.zL i) ∈ (F.toShores.rangeAct act₀ rl).actual)
  (zR_actual : ∀ j, F.toShores.hmU (F.zR j) ∈ (F.toShores.rangeAct act₀ rl).actual)
  (ha : ∀ k, F.toShores.ShoreActual k (F.toShores.rangeAct act₀ rl)) (h₀ : ActualFiniteRays act₀)
  (c₀ : Fin F.hL × Fin F.hR) (k : Fin F.hR ⊕ Fin F.hL) {Y : Type} [Fintype Y] [DecidableEq Y]
  (K₀ : PairCode (F.toShores.sh k).S.X allMaps Y)

namespace PairCode

/-- The actual matrices of the coordinates at a shore of the family: those whose map of the two letters is a
supported actual map of the words. -/
def FamBank (Q : Matrix (Y × Y) (Y × Y) ℂ) : Prop :=
  ∃ h : K₀.natural Q, (hm (B := F.toShores.read) (X := .tensor (.letter (.D k)) (.letter (.D k)))
    (Y := .tensor (.letter (.D k)) (.letter (.D k))) (K₀.map Q h)) ∈ (F.toShores.rangeAct act₀ rl).actual

/-- The coordinates of the two letters at a shore of the family read in the words of the family. -/
def famWordCode : PairCode (F.toShores.liftProbe k) (F.toShores.rangeAct act₀ rl) Y :=
  PairCode.liftShoreWords F.toShores k K₀ (F.toShores.rangeAct act₀ rl) (FamBank F act₀ rl k K₀)
    (fun Q h hb => by
      obtain ⟨h', hm'⟩ := hb
      exact hm')

/-- **Coordinates of the square of the probe at a shore of the family** (the construction of the lift in Lemma 15.16),
on the chain datum of the cell `c₀` with the projection letters. -/
def famPowerCoordinates :
    ProbeCoordinates (((F.cellInputs (F.toShores.rangeAct act₀ rl) cup_actual cap_actual seed_actual zL_actual
      zR_actual ha (F.toShores.rangeAct_finite act₀ rl h₀) c₀).sideOf
        (F.toShores.shoreToWords k (F.toShores.rangeAct act₀ rl) (ha k))).inl
      (extAct F.toShores.read (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
        (fun a => (rl a).proj))
      (fun f hf => extAct_inl _ _ _ _ _ f hf) (extAct_finite _ _ _ _ _ h₀)) 2 (Y × Y) :=
  PairCode.powerCoordinates
    (I := F.cellInputs (F.toShores.rangeAct act₀ rl) cup_actual cap_actual seed_actual zL_actual zR_actual ha
      (F.toShores.rangeAct_finite act₀ rl h₀) c₀)
    (S := F.toShores.shoreToWords k (F.toShores.rangeAct act₀ rl) (ha k))
    (famWordCode F act₀ rl k K₀)
    (extAct F.toShores.read (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
      (fun a => (rl a).proj))
    (fun f hf => extAct_inl _ _ _ _ _ f hf) (extAct_finite _ _ _ _ _ h₀)
    (fun P hP idem sa => extSplit (fun a => (rl a).iso) (fun a => (rl a).proj) P hP idem sa)

/-- **The coordinates of the square at a shore of the family carry the COPY product to the product of the probe.** -/
theorem fam_product_coordinates :
    ProductCoordinates (famPowerCoordinates F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀
      k K₀) :=
  PairCode.product_coordinates
    (I := F.cellInputs (F.toShores.rangeAct act₀ rl) cup_actual cap_actual seed_actual zL_actual zR_actual ha
      (F.toShores.rangeAct_finite act₀ rl h₀) c₀)
    (S := F.toShores.shoreToWords k (F.toShores.rangeAct act₀ rl) (ha k))
    (famWordCode F act₀ rl k K₀)
    (extAct F.toShores.read (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
      (fun a => (rl a).proj))
    (fun f hf => extAct_inl _ _ _ _ _ f hf) (extAct_finite _ _ _ _ _ h₀)
    (fun P hP idem sa => extSplit (fun a => (rl a).iso) (fun a => (rl a).proj) P hP idem sa)

end PairCode

/-- **The chain datum of a cell of the family on the words with the projection letters** Lemma 15.16; Section 44. -/
abbrev famExtDatum :
    ChainData (dagger (extRead act₀ F.toShores.read) (bimMonoidalDagger (F := Fr)))
      (extAct F.toShores.read (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
        (fun a => (rl a).proj)) :=
  (F.cellInputs (F.toShores.rangeAct act₀ rl) cup_actual cap_actual seed_actual zL_actual zR_actual ha
    (F.toShores.rangeAct_finite act₀ rl h₀) c₀).chainData.ext rl h₀

/-- **The chains of all the shores of the family** on the chain datum of a cell with the projection letters. -/
abbrev famExtChains : Fin F.hR ⊕ Fin F.hL →
    (famExtDatum F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀).ProbeChain :=
  fun k => (F.chains (F.toShores.rangeAct act₀ rl) cup_actual cap_actual seed_actual zL_actual zR_actual ha
    (F.toShores.rangeAct_finite act₀ rl h₀) c₀ k).inl
      (extAct F.toShores.read (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
        (fun a => (rl a).proj))
      (fun f hf => extAct_inl _ _ _ _ _ f hf) (extAct_finite _ _ _ _ _ h₀)

/-- The probe sides of all the shores of the family on the chain datum of a cell with the projection letters. -/
abbrev famExtSides : Fin F.hR ⊕ Fin F.hL →
    (famExtDatum F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀).ProbeSide :=
  (famExtDatum F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀).chainSides
    (famExtChains F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀)

section Family

variable {Y : Fin F.hR ⊕ Fin F.hL → Type} [hY : ∀ k, Fintype (Y k)] [hY' : ∀ k, DecidableEq (Y k)]
  (K : ∀ k, PairCode (F.toShores.sh k).S.X allMaps (Y k))

/-- **Coordinates of the square of the probe at every shore of the family** (the construction of the lift in
Lemma 15.16), on the chain datum of the cell `c₀` with the projection letters. -/
def famCoordinates : ∀ k, ProbeCoordinates
    (famExtSides F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀ k) 2 (Y k × Y k)
  | .inl j => PairCode.famPowerCoordinates F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀
      (.inl j) (K (.inl j))
  | .inr l => PairCode.famPowerCoordinates F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀
      (.inr l) (K (.inr l))

/-- **The coordinates at every shore carry the COPY product to the product of the probe.** -/
theorem fam_products : ∀ k, ProductCoordinates
    (famCoordinates F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀ K k)
  | .inl j => PairCode.fam_product_coordinates F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀
      c₀ (.inl j) (K (.inl j))
  | .inr l => PairCode.fam_product_coordinates F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀
      c₀ (.inr l) (K (.inr l))

end Family

end SymPlGH.Evaluation.Odd.Detectors
