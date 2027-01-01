module

public import SymPlGH.Evaluation.Odd.Chains.PsiCorner
public import SymPlGH.Evaluation.Odd.Chains.WordsSupport
public import SymPlGH.Evaluation.Odd.Chains.InlWords
public import SymPlGH.Evaluation.Odd.Detectors.ProbeFamily

/-!
# The chains of every position in one word category (Section 44 and Lemma 15.16)

See Section 44 and Lemma 15.16 (for every old position, on each shore, the full chain is fixed at that
position, and the full chains of the two shores have matching corners at each position) and Lemma 15.16 for the
inputs read in the words.

* `SupportPairInputs.sideOf`: the probe side (the descended probe with its chain and mate) of any shore on the wire of
  inputs of Lemma 15.16, whatever its positions; the two sides of the chain datum are those of the two shores
  (`side_false`, `side_true`).
* `SupportPairInputs.leftChainOf`, `rightChainOf`: the chain of any left (mirror) shore on the wire of the inputs, with
  their positions, as a chain of the chain datum of the inputs; the two shores of the inputs give its two chains
  (`leftChainOf_left`, `rightChainOf_right`).
* `ChainData.ProbeSide.inl`, `ChainData.ProbeChain.inl`: a probe side and a chain of a chain datum of words read on
  the words with more letters (`ChainData.inl`), with the sides and chains of the datum read there (`side_inl`,
  `leftChain_inl`, `rightChain_inl`).
* `ReadWords.SupportPairFamPre`: **the inputs of Lemma 15.16 at every cell**: the wire, the positions and
  the dimensions, a left
  shore at every right position and a mirror shore at every left position; `SupportPairFamPre.cell c`: the inputs of the
  cell `c = (i, j)` in `C` (the left shore at `j`, the mirror shore at `i`), which carry the chart data of the cell;
  `SupportPairPre.toFam`: the inputs of one cell, with the same two shores at every position.
* `SupportPairFamPre.toShores`, `read`: all the shores on the one wire and the letters of the family;
  `SupportPairFamPre.cellInputs`: the inputs of every cell in the one word category; `SupportPairFamPre.chains c₀`: the chains of
  all the shores on the chain datum of the cell `c₀`; `cellInputs_chainData`: the chain datum of the cell `c` is that
  of `c₀` with the chains of the two shores at `c`, by definition.
* `SupportPairFamPre.chartToWords`: the chart data at `c₀` in the words, from the chart data of the cell `c₀` in `C`;
  `SupportPairFamPre.psiToWords`: the maps `Ψ` at `c` into the product of the chains of the two shores at `c`, from
  those of the cell `c` in `C`; `SupportPairFamPre.fullSupport`: the full support of the wires in the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
open EndAlgebra EndAlgebra.FrobeniusProbe

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace SupportPairInputs

variable {act : ActualClass d} (I : SupportPairInputs d act)

/-- **The probe side of a shore on the wire of the inputs** (Lemma 15.16): its descended probe with its chain `R`
and the genuine mate `Rᵛ`, whatever its positions. -/
def sideOf {ho hp : ℕ} {own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}
    (S : ShoreData act I.Wi I.dim own opp) : I.chainData.ProbeSide :=
  ⟨S.probe, S.chainPassage, S.matePassage, S.chain_actual, S.mate_actual I.cup_actual I.cap_actual⟩

/-- **The chain of a left shore on the wire of the inputs** (Lemma 15.16): the probe side of a shore with the
positions of the inputs, with the laws of its chain. -/
def leftChainOf (S : ShoreData act I.Wi I.dim I.zL I.zR) : I.chainData.ProbeChain where
  toProbeSide := I.sideOf S
  mul_actual := S.probe_mul_actual
  unit_actual := S.probe_unit_actual
  positions := ⟨S.own_commute, S.opp_commute⟩
  toW_mul := S.chain_mul
  toW_unit := S.chain_unit
  toWd_mul := S.mate_mul
  toWd_unit := S.mate_unit
  toW_seed := S.chain_seed
  mate := S.mate_cup

/-- **The chain of a mirror shore on the wire of the inputs** (Lemma 15.16): the probe side of a shore whose own
positions are the right ones, with the laws of its chain. -/
def rightChainOf (S : ShoreData act I.Wi I.dim I.zR I.zL) : I.chainData.ProbeChain where
  toProbeSide := I.sideOf S
  mul_actual := S.probe_mul_actual
  unit_actual := S.probe_unit_actual
  positions := ⟨S.opp_commute, S.own_commute⟩
  toW_mul := S.chain_mul
  toW_unit := S.chain_unit
  toWd_mul := S.mate_mul
  toWd_unit := S.mate_unit
  toW_seed := S.chain_seed
  mate := S.mate_cup

end SupportPairInputs

namespace ChainData

open ReadWords

variable {L Ξ : Type} {B : L → C} {B' : Ξ → C} {act : ActualClass (dagger B d)} {D : ChainData (dagger B d) act}
  (act' : ActualClass (dagger (Sum.elim B B') d))
  (hact : ∀ {u w : ReadWords.Words B} (f : u ⟶ w), f ∈ act.actual → inlHom (B' := B') f ∈ act'.actual)
  (finite' : ActualFiniteRays act')

/-- **A probe side on the words with more letters** (Lemma 15.16): the probe and its passages read as before. -/
def ProbeSide.inl (s : D.ProbeSide) : (D.inl act' hact finite').ProbeSide :=
  ⟨frobeniusInl s.probe, passageInl s.toW, passageInl s.toWd, hact _ s.toW_actual, hact _ s.toWd_actual⟩

/-- **A chain on the words with more letters** (Lemma 15.16): the probe side read as before, with
the laws of its chain. -/
def ProbeChain.inl (T : D.ProbeChain) : (D.inl act' hact finite').ProbeChain where
  toProbeSide := T.toProbeSide.inl act' hact finite'
  mul_actual := hact _ T.mul_actual
  unit_actual := hact _ T.unit_actual
  positions := ⟨fun i => unitCommutes_inl (T.positions.1 i), fun j => unitCommutes_inl (T.positions.2 j)⟩
  toW_mul := mulNatural_inl T.toW_mul
  toW_unit := unitFlip_inl T.toW_unit
  toWd_mul := mulNatural_inl T.toWd_mul
  toWd_unit := unitFlip_inl T.toWd_unit
  toW_seed := transparent_inl T.toW_seed
  mate := cupPasses_inl T.mate

end ChainData

namespace ReadWords

variable {act' : ActualClass d}

/-- **The inputs of Lemma 15.16 at every cell of the support pair** (Section 44 and Lemma 15.16): the wire, the
positions and the dimensions of `SupportPairPre`, a left shore at every right position and a mirror shore at every left
position. -/
structure SupportPairFamPre (d : MonoidalDagger C) (act : ActualClass d) where
  Wi : WireData d
  cup_actual : Wi.cup ∈ act.actual
  cap_actual : Wi.cap ∈ act.actual
  seed_actual : Wi.seed ∈ act.actual
  hL : ℕ
  hR : ℕ
  zL : Fin hL → (𝟙_ C ⟶ 𝟙_ C)
  zR : Fin hR → (𝟙_ C ⟶ 𝟙_ C)
  zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0
  zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0
  zL_sum : ∑ i, zL i = 𝟙 (𝟙_ C)
  zR_sum : ∑ j, zR j = 𝟙 (𝟙_ C)
  zL_actual : ∀ i, zL i ∈ act.actual
  zR_actual : ∀ j, zR j ∈ act.actual
  dim : DimData d
  left : Fin hR → ShoreData act Wi dim zL zR
  right : Fin hL → ShoreData act Wi dim zR zL

namespace SupportPairFamPre

variable (F : SupportPairFamPre d act')

/-- **The inputs of the cell `c = (i, j)`** in `C`: the left shore at the right position `j` and the mirror shore at
the left position `i`. -/
def cell (c : Fin F.hL × Fin F.hR) : SupportPairPre d act' where
  Wi := F.Wi
  cup_actual := F.cup_actual
  cap_actual := F.cap_actual
  seed_actual := F.seed_actual
  hL := F.hL
  hR := F.hR
  zL := F.zL
  zR := F.zR
  zL_idem := F.zL_idem
  zR_idem := F.zR_idem
  zL_actual := F.zL_actual
  zR_actual := F.zR_actual
  dim := F.dim
  left := F.left c.2
  right := F.right c.1
  zL_sum := F.zL_sum
  zR_sum := F.zR_sum

/-- The shores of the family: `inl j` the left shore at the right position `j`, `inr i` the mirror shore at the
left position `i`. -/
def shoreAt : Fin F.hR ⊕ Fin F.hL → ShorePack act' F.Wi F.dim
  | .inl j => ⟨F.hL, F.hR, F.zL, F.zR, F.left j⟩
  | .inr i => ⟨F.hR, F.hL, F.zR, F.zL, F.right i⟩

/-- All the shores of the family on the one wire. -/
abbrev toShores : Shores act' (Fin F.hR ⊕ Fin F.hL) := ⟨F.Wi, F.dim, F.shoreAt⟩

/-- The reading of the letters of the family. -/
abbrev read : ShoreLetter (Fin F.hR ⊕ Fin F.hL) → C := F.toShores.read

/-- The left shore at the right position of a cell. -/
abbrev pc (c : Fin F.hL × Fin F.hR) : Fin F.hR ⊕ Fin F.hL := .inl c.2

/-- The mirror shore at the left position of a cell. -/
abbrev qc (c : Fin F.hL × Fin F.hR) : Fin F.hR ⊕ Fin F.hL := .inr c.1

variable (act : ActualClass (dagger F.read d))
  (cup_actual : F.toShores.liftWire.cup ∈ act.actual) (cap_actual : F.toShores.liftWire.cap ∈ act.actual)
  (seed_actual : F.toShores.liftWire.seed ∈ act.actual)
  (zL_actual : ∀ i, F.toShores.hmU (F.zL i) ∈ act.actual) (zR_actual : ∀ j, F.toShores.hmU (F.zR j) ∈ act.actual)
  (ha : ∀ k, F.toShores.ShoreActual k act) (finite : ActualFiniteRays act)

/-- **The inputs of the cell `c` in the word category of the family** (Lemma 15.16): the wire and the positions of the
family with the left shore at `j` and the mirror shore at `i`. -/
def cellInputs (c : Fin F.hL × Fin F.hR) : SupportPairInputs (dagger F.read d) act :=
  F.toShores.inputs act cup_actual cap_actual seed_actual F.zL_idem F.zR_idem F.zL_sum F.zR_sum zL_actual zR_actual
    (F.toShores.shoreToWords (.inl c.2) act (ha _)) (F.toShores.shoreToWords (.inr c.1) act (ha _)) finite

local notation "Ic" => cellInputs F act cup_actual cap_actual seed_actual zL_actual zR_actual ha finite

/-- **The chains of all the shores** on the chain datum of the cell `c₀` (Section 44): the left shore at `j` (`inl j`)
and the mirror shore at `i` (`inr i`), with their chains and genuine mates. -/
def chains (c₀ : Fin F.hL × Fin F.hR) : Fin F.hR ⊕ Fin F.hL → (Ic c₀).chainData.ProbeChain
  | .inl j => (Ic c₀).leftChainOf (F.toShores.shoreToWords (.inl j) act (ha _))
  | .inr i => (Ic c₀).rightChainOf (F.toShores.shoreToWords (.inr i) act (ha _))

/-- **A map of `Y Yᵛ` into the product of the probes of the two shores at `c`, read in the words** on the chain
datum of `c₀`. -/
def liftProdAt (c₀ c : Fin F.hL × Fin F.hR) : ∀ b : Bool,
    (F.Wi.letter b ⊗ F.Wi.letter (!b) ⟶ (F.left c.2).probe.obj ⊗ (F.right c.1).probe.obj) →
    ((Ic c₀).chainData.letter b ⊗ (Ic c₀).chainData.letter (!b) ⟶
      (chains F act cup_actual cap_actual seed_actual zL_actual zR_actual ha finite c₀ (F.pc c)).probe.obj ⊗
        (chains F act cup_actual cap_actual seed_actual zL_actual zR_actual ha finite c₀ (F.qc c)).probe.obj)
  | false, f => hm f
  | true, f => hm f

/-- **The maps `Ψ` at a cell in the words of the family** (Section 44): the maps `Ψ` of the cell `c` in `C`
(`SupportPairPre.PsiData`), actual in the words, into the product of the chains of the two shores at `c`, on the chain
datum of `c₀`. -/
def psiToWords (c₀ c : Fin F.hL × Fin F.hR) (P : (F.cell c).PsiData c)
    (hΨ : ∀ b, liftProdAt F act cup_actual cap_actual seed_actual zL_actual zR_actual ha finite c₀ c b (P.Ψ b) ∈
      act.actual) :
    (Ic c₀).chainData.SidePsi
      (chains F act cup_actual cap_actual seed_actual zL_actual zR_actual ha finite c₀ (F.pc c)).toProbeSide
      (chains F act cup_actual cap_actual seed_actual zL_actual zR_actual ha finite c₀ (F.qc c)).toProbeSide c where
  Ψ b := liftProdAt F act cup_actual cap_actual seed_actual zL_actual zR_actual ha finite c₀ c b (P.Ψ b)
  Ψ_actual := hΨ
  Ψ_supp b := by
    have h := P.Ψ_supp b
    cases b
    · ext; exact h
    · ext; exact h
  Ψ_coev b := by
    obtain ⟨s, hs, h⟩ := P.Ψ_coev b
    refine ⟨s, hs, ?_⟩
    cases b
    · ext; exact h
    · ext; exact h
  Ψ_iso b := by
    obtain ⟨κ, hκ, h⟩ := P.Ψ_iso b
    refine ⟨κ, hκ, ?_⟩
    cases b
    · ext; exact h
    · ext; exact h

/-- **The chart data at `c₀` in the words of the family** (Section 44): from the chart data of the
cell `c₀` in `C`, whose projections, changes of realization and maps `Ψ` are actual in the words. -/
def chartToWords (c₀ : Fin F.hL × Fin F.hR) (CP : (F.cell c₀).ChartPre c₀)
    (hπA : ∀ b, F.toShores.liftCut act cup_actual cap_actual seed_actual F.zL_idem F.zR_idem F.zL_sum F.zR_sum
      zL_actual zR_actual (F.toShores.shoreToWords (.inl c₀.2) act (ha _))
      (F.toShores.shoreToWords (.inr c₀.1) act (ha _)) finite b (CP.A.π b) ∈ act.actual)
    (hθA : F.toShores.liftTheta act cup_actual cap_actual seed_actual F.zL_idem F.zR_idem F.zL_sum F.zR_sum
      zL_actual zR_actual (F.toShores.shoreToWords (.inl c₀.2) act (ha _))
      (F.toShores.shoreToWords (.inr c₀.1) act (ha _)) finite CP.A.θ ∈ act.actual)
    (hπB : ∀ b, F.toShores.liftCut act cup_actual cap_actual seed_actual F.zL_idem F.zR_idem F.zL_sum F.zR_sum
      zL_actual zR_actual (F.toShores.shoreToWords (.inl c₀.2) act (ha _))
      (F.toShores.shoreToWords (.inr c₀.1) act (ha _)) finite b (CP.B.π b) ∈ act.actual)
    (hθB : F.toShores.liftTheta act cup_actual cap_actual seed_actual F.zL_idem F.zR_idem F.zL_sum F.zR_sum
      zL_actual zR_actual (F.toShores.shoreToWords (.inl c₀.2) act (ha _))
      (F.toShores.shoreToWords (.inr c₀.1) act (ha _)) finite CP.B.θ ∈ act.actual)
    (hΨ : ∀ b, liftProdAt F act cup_actual cap_actual seed_actual zL_actual zR_actual ha finite c₀ c₀ b (CP.Ψ b) ∈
      act.actual) :
    (Ic c₀).chainData.ChartData c₀ where
  A := Shores.liftAlgebra (fun i => F.toShores.hmU (F.zL i)) (fun j => F.toShores.hmU (F.zR j)) (fun _ => rfl)
    (fun _ => rfl) CP.A hπA hθA
  B := Shores.liftAlgebra (fun j => F.toShores.hmU (F.zR j)) (fun i => F.toShores.hmU (F.zL i)) (fun _ => rfl)
    (fun _ => rfl) CP.B hπB hθB
  Ψ b := liftProdAt F act cup_actual cap_actual seed_actual zL_actual zR_actual ha finite c₀ c₀ b (CP.Ψ b)
  Ψ_actual := hΨ
  Ψ_supp b := by
    have h := CP.Ψ_supp b
    cases b
    · ext; exact h
    · ext; exact h
  Ψ_coev b := by
    obtain ⟨s, hs, h⟩ := CP.Ψ_coev b
    refine ⟨s, hs, ?_⟩
    cases b
    · ext; exact h
    · ext; exact h
  Ψ_iso b := by
    obtain ⟨κ, hκ, h⟩ := CP.Ψ_iso b
    refine ⟨κ, hκ, ?_⟩
    cases b
    · ext; exact h
    · ext; exact h

/-- **The full support of the wires in the words of the family** (Lemma 15.16), from that of a cell in `C`. -/
theorem fullSupport (c₀ : Fin F.hL × Fin F.hR) (h : (F.cell c₀).WireSupport) : (Ic c₀).chainData.FullSupport :=
  F.toShores.inputs_fullSupport act cup_actual cap_actual seed_actual F.zL_idem F.zR_idem F.zL_sum F.zR_sum zL_actual
    zR_actual (F.toShores.shoreToWords (.inl c₀.2) act (ha _)) (F.toShores.shoreToWords (.inr c₀.1) act (ha _))
    finite h.W h.Wd

end SupportPairFamPre

end ReadWords

end SymPlGH.Evaluation.Odd.Chains
