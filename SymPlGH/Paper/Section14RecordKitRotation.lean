module

public import SymPlGH.Paper.Section14RecordKitValues
public import SymPlGH.Paper.Section14RecordKitTransportReal
public import SymPlGH.Paper.Section14RecordFormsMaps
public import SymPlGH.Paper.WireSystemRouteBoxRotation

/-!
# The rotation fields of the kit at the matrix of the datum (proof of Lemma 14.23, `Boxes`)

The rule for the rotation of a base-vector form carries the base vector of a bank wire type `b` across a string `Q`
of wire types by the inverse map `β` of `Q` past the bank wire type `rotWire s Q b`, the bank wire type of the vacuum
whose current the transport of the spelled string `Y` carries to the current `N` of `b`. At the kit of the matrix of
the datum this map is the bent transport `τ` of the table (`FoldedExtraction.tauG`):

* it goes from `rotWire s Q b` followed by `Q` to `Q` followed by `b` (`rotWire_src`, `rotWire_tgt`), and `rotWire`
  stays in the bank of its side (`rotWire_bank`);
* it carries the base vector of `rotWire s Q b` across `Q` to the constant `rotC s Q b`, the scale of `τ`, times the
  base vector of `b` (`rotWire_sends`, from `FoldedExtraction.carries_tauOpt`), `rotC s Q b ≠ 0` (`rotC_ne`);
* it commutes with the passages of both colours (`rotWire_natural`, from `FoldedExtraction.ndn_tauOpt`) and is a map
  of the system (`rotWire_gen`, from `isRealisableMap_tauG`);
* the fixed scalar `rotConst R L Q` is the inverse of the product of the constants of the present sides
  (`rotConst_eq`).

Proof of Lemma 14.23 (`Boxes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-! ## The data of a rotation -/

/-- **The wire carried across `Q` to the bank wire type `b` of the side `s`**: the bank wire type of the vacuum of the
current of `b` transported across the spelled string of `Q`. -/
def rotWire (s : Bool) (Q : Word) (b : ℕ) : ℕ :=
  bankBlock s ((routeExtraction X).vacuumOf ((routeExtraction X).transported (expandW (routeBlocks X).wl Q) ((routeExtraction X).vacLetter ((routeBanks X).vacOf b))))

/-- The orientation flag of the transport node of a rotation: the inverse map `β`. -/
def rotInv : Bool := true

/-- **The constant of the transport of `Q` at the bank wire type `b`**: the scale of the bent transport. -/
def rotC : Bool → Word → ℕ → ℂ := fun _ Q b =>
  (routeLetters X).K.complexEmbedding ((routeExtraction X).tauScale (expandW (routeBlocks X).wl Q) (some ((routeBanks X).vacOf b)))

/-- The scale of the transport of the current of `b` across the spelled string of `Q`; `1` across the empty string. -/
def rotScaleOf (Q : Word) (b : ℕ) : (routeLetters X).K.K :=
  if expandW (routeBlocks X).wl Q = [] then 1 else (((routeExtraction X).transportScale (expandW (routeBlocks X).wl Q) ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)) : (routeLetters X).K.Kˣ) :
    (routeLetters X).K.K)

/-- **The index of the fixed scalar of a rotation** with the wires `R`, `L` across `Q`: the product of the scales of
the transports of the present sides. -/
def rotConst (R L : Option ℕ) (Q : Word) : ℕ :=
  rotPairIdx X (R.elim 1 (rotScaleOf X Q)) (L.elim 1 (rotScaleOf X Q))

variable {X}

theorem bankWire_digits {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) :
    (routeBanks X).vacOf b ∈ (𝕋).vacua s ∧ b = bankBlock s ((routeBanks X).vacOf b) := by
  obtain ⟨ω, hω, rfl⟩ := List.mem_map.1 hb
  show bankBlock s ω / 4 / 2 ∈ _ ∧ bankBlock s ω = bankBlock s (bankBlock s ω / 4 / 2)
  rw [(bankBlock_digits s ω).2.1]
  exact ⟨hω, rfl⟩

theorem mem_bankWires {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) : b ∈ bankWires X := by
  cases s
  · exact List.mem_append_left _ hb
  · exact List.mem_append_right _ hb

/-- Across a string the factor of a vacuum becomes the vacuum of its transported current. -/
theorem crossF_vac {s : Bool} {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) (Y : Word) :
    (routeExtraction X).crossF Y (some ω) = some ((routeExtraction X).vacuumOf ((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω))) := by
  by_cases hY : Y = []
  · subst hY
    rw [(routeExtraction X).crossF_nil]
    show some ω = some ((routeExtraction X).vacuumOf (trW (routeLetters X).letterTr [] ((routeExtraction X).vacLetter ω)))
    rw [show trW (routeLetters X).letterTr [] ((routeExtraction X).vacLetter ω) = (routeExtraction X).vacLetter ω from rfl, (routeExtraction X).vacuumOf_letter s ω hω]
  · rw [(routeExtraction X).crossF_of_ne hY]
    rfl

/-- The facts of the carried wire: its vacuum is in the bank of the side and carries the transported current, and the
transport of the dual string brings it back. -/
theorem rotWire_facts {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) :
    (routeExtraction X).vacuumOf ((routeExtraction X).transported (expandW (routeBlocks X).wl Q) ((routeExtraction X).vacLetter ((routeBanks X).vacOf b))) ∈ (𝕋).vacua s ∧
      (routeExtraction X).vacLetter ((routeExtraction X).vacuumOf ((routeExtraction X).transported (expandW (routeBlocks X).wl Q) ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)))) =
        (routeExtraction X).transported (expandW (routeBlocks X).wl Q) ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)) ∧
      rotWire X s Q b ∈ (routeBanks X).banks s ∧
      (routeBanks X).vacOf (rotWire X s Q b) =
        (routeExtraction X).vacuumOf ((routeExtraction X).transported (expandW (routeBlocks X).wl Q) ((routeExtraction X).vacLetter ((routeBanks X).vacOf b))) ∧
      sideOf (rotWire X s Q b / 4) = s := by
  obtain ⟨hω, -⟩ := bankWire_digits hb
  obtain ⟨hω', hl⟩ := (routeExtraction X).transportMem s _ hω (expandW (routeBlocks X).wl Q) (expandW_old (routeBlocks X) Q)
    (expandW_based (routeBlocks X) Q)
  exact ⟨hω', hl, List.mem_map_of_mem hω', (bankBlock_digits s _).2.1, (bankBlock_digits s _).2.2⟩

/-- The target of the inverse transport at the carried wire is `b`. -/
theorem rotTarget_rotWire {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) :
    rotTargetVac X Q (rotWire X s Q b) = (routeBanks X).vacOf b ∧ rotTarget X Q (rotWire X s Q b) = b := by
  obtain ⟨hω, hbe⟩ := bankWire_digits hb
  obtain ⟨-, hl, -, hv, hs⟩ := rotWire_facts hb Q
  have e : rotTargetVac X Q (rotWire X s Q b) = (routeBanks X).vacOf b := by
    unfold rotTargetVac
    rw [hv, hl, (routeExtraction X).transportedDual s _ hω (expandW (routeBlocks X).wl Q) (expandW_old (routeBlocks X) Q) (expandW_based (routeBlocks X) Q),
      (routeExtraction X).vacuumOf_letter s _ hω]
  refine ⟨e, ?_⟩
  unfold rotTarget
  rw [e, hs, ← hbe]

theorem rotWire_bank {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) :
    rotWire X s Q b ∈ (routeBanks X).banks s :=
  (rotWire_facts hb Q).2.2.1

variable (r : ℕ)

/-- **The inverse map `β` at the carried wire** is the bent transport from `rotWire s Q b` followed by `Q` to `Q`
followed by `b`. -/
theorem transport_rotWire {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) :
    (recordKit X r).transport Q (rotWire X s Q b) (rotInv) =
      ⟨[(rotWire X s Q b, false)] ++ Q, Q ++ [(b, false)], fun o i =>
        (routeLetters X).K.complexEmbedding ((routeExtraction X).tauG (expandW (routeBlocks X).wl Q) (some ((routeBanks X).vacOf b))
          (expandI (routeLetters X).dim (routeBlocks X).wl (Q ++ [(b, false)]) o)
          (expandI (routeLetters X).dim (routeBlocks X).wl ([(rotWire X s Q b, false)] ++ Q) i))⟩ := by
  rw [rotInv, recordKit_transport_bank X r (mem_bankWires (rotWire_bank hb Q))]
  obtain ⟨h₁, h₂⟩ := rotTarget_rotWire hb Q
  unfold bentTransport
  rw [h₁, h₂]

theorem rotWire_src {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) :
    ((recordKit X r).transport Q (rotWire X s Q b) rotInv).src = [(recordKit X r).wire (rotWire X s Q b)] ++ Q := by
  rw [transport_rotWire r hb]
  rfl

theorem rotWire_tgt {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) :
    ((recordKit X r).transport Q (rotWire X s Q b) rotInv).tgt = Q ++ [(recordKit X r).wire b] := by
  rw [transport_rotWire r hb]
  rfl

theorem rotC_ne (s : Bool) (Q : Word) (b : ℕ) : rotC X s Q b ≠ 0 := fun h =>
  (routeExtraction X).tauScale_ne_zero _ _ ((map_eq_zero_iff _ (routeLetters X).K.complexEmbedding.injective).1 h)

/-! ## The spelled strings -/

theorem expandW_rotSrc {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) :
    expandW (routeBlocks X).wl ([(rotWire X s Q b, false)] ++ Q) =
      [((routeExtraction X).transported (expandW (routeBlocks X).wl Q) ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)), true)] ++ expandW (routeBlocks X).wl Q := by
  obtain ⟨hω', hl, -, -, -⟩ := rotWire_facts hb Q
  rw [expandW_append]
  congr 1
  show wholeWord (routeBlocks X).wl (rotWire X s Q b, false) ++ [] = _
  rw [List.append_nil]
  show routeWl X (rotWire X s Q b) = _
  unfold rotWire
  rw [routeWl_bank hω', hl]

theorem expandW_rotTgt {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) :
    expandW (routeBlocks X).wl (Q ++ [(b, false)]) = expandW (routeBlocks X).wl Q ++ [((routeExtraction X).vacLetter ((routeBanks X).vacOf b), true)] := by
  obtain ⟨hω, hbe⟩ := bankWire_digits hb
  rw [expandW_append]
  congr 1
  show wholeWord (routeBlocks X).wl (b, false) ++ [] = _
  rw [List.append_nil]
  show routeWl X b = _
  conv_lhs => rw [hbe]
  exact routeWl_bank hω

/-! ## The bent transport on the table -/

/-- A word program fits the addresses of a fusion with a crossing address reading a given string of wires based at
the source one. -/
theorem exists_fits_word (Y : Word) (old : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (based : PathChain (𝕋).letterPath 1 Y) :
    ∃ (F : FuseAddrs) (ws : WordProgram) (cross : List ℕ) (x : ℕ),
      (𝕋).FuseFits (routeExtraction X) F ws cross ∧ x ∈ cross ∧ ws.word x = Y := by
  classical
  obtain ⟨ws₀, addr, hws⟩ := exists_program [Y]
  have hr := hws Y (by simp)
  have fits := (routeExtraction X).fuseFits_more (ws := ws₀) (rs := [addr Y]) (rows := [])
    (by intro r hr'; rw [List.mem_singleton] at hr'; rw [hr', hr.2]; exact ⟨hr.1, old, based⟩)
    (by simp)
  have hc : (addr Y, false) ∈ fuseEntries ws₀.length (routeExtraction X).vacLetters [addr Y] := by simp [fuseEntries]
  refine ⟨_, _, _, _, fits, List.mem_map_of_mem hc, ?_⟩
  rw [(routeExtraction X).word_fuseCrossAddr (by simpa using hr.1) (by simp) hc]
  simp [portWord, WordProgram.word_append _ _ hr.1, hr.2]

/-- **The bent transport is a map of the system** on the table: realisable and natural for the passages of both
strands. -/
theorem isSystemMap_tauG {s : Bool} {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) (Y : Word)
    (old : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) (based : PathChain (𝕋).letterPath 1 Y) :
    IsSystemMap X ([((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω), true)] ++ Y) (Y ++ [((routeExtraction X).vacLetter ω, true)])
      ((routeExtraction X).tauG Y (some ω)) := by
  obtain ⟨F, ws, cross, x, fits, hx, hw⟩ := exists_fits_word Y old based
  have hfac : (𝕋).FactorOK s (some ω) := fun ω' e => by cases e; exact hω
  have N := ((routeExtraction X).ndn_tauOpt fits hx hfac).2
  obtain ⟨hω', hl⟩ := (routeExtraction X).transportMem s ω hω Y old based
  have eS : (routeExtraction X).vacW ((routeExtraction X).crossF (ws.word x) (some ω)) ++ ws.word x =
      [((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω), true)] ++ Y := by
    rw [hw, crossF_vac hω Y]
    show [((routeExtraction X).vacLetter _, true)] ++ Y = _
    rw [hl]
  have eT : ws.word x ++ (routeExtraction X).vacW (some ω) = Y ++ [((routeExtraction X).vacLetter ω, true)] := by rw [hw]; rfl
  rw [eS, eT, hw] at N
  have hM : (routeExtraction X).vacLetter ω ∈ (𝕋).oldLetters := (routeExtraction X).letterOld s ω hω
  have oldS : ∀ a ∈ [((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω), true)] ++ Y, a.1 ∈ (𝕋).oldLetters := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · rw [List.mem_singleton.1 h, ← hl]; exact (routeExtraction X).letterOld s _ hω'
    · exact old a h
  have oldT : ∀ a ∈ Y ++ [((routeExtraction X).vacLetter ω, true)], a.1 ∈ (𝕋).oldLetters := fun a ha =>
    (List.mem_append.1 ha).elim (old a) (fun h => by rw [List.mem_singleton.1 h]; exact hM)
  exact ⟨isRealisableMap_tauG hω Y old,
    fun s' => isNaturalMap_old_of_alphabet oldS oldT (N _ (mem_strandPasses s'))⟩

/-- **The bent transport carries the vacuum across the string** on the table, read with the vacuum of the transported
current on its one letter. -/
theorem tauG_carry {s : Bool} {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) (Y : Word) (old : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (based : PathChain (𝕋).letterPath 1 Y) (z x : List ℕ) (vz : Valid (𝕋).old.dim Y z)
    (vx : Valid (𝕋).old.dim Y x) (u : ℕ) (hu : u < (𝕋).old.dim ((routeExtraction X).vacLetter ω)) :
    ∑ n ∈ Finset.range ((𝕋).old.dim ((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω))),
        (routeExtraction X).tauG Y (some ω) (z ++ [u]) ([n] ++ x) *
          (𝕋).old.coupon ((routeExtraction X).vacuumOf ((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω))) []
            [((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω), true)] [n] [] =
      (routeExtraction X).tauScale Y (some ω) * (if z = x then 1 else 0) * (𝕋).old.coupon ω [] [((routeExtraction X).vacLetter ω, true)] [u] [] := by
  obtain ⟨F, ws, cross, x₀, fits, hx, hw⟩ := exists_fits_word Y old based
  have hfac : (𝕋).FactorOK s (some ω) := fun ω' e => by cases e; exact hω
  have Cv := (routeExtraction X).carries_tauOpt fits hx hfac
  rw [hw, crossF_vac hω Y] at Cv
  obtain ⟨hω', hl⟩ := (routeExtraction X).transportMem s ω hω Y old based
  have hM : (routeExtraction X).vacLetter ω ∈ (𝕋).oldLetters := (routeExtraction X).letterOld s ω hω
  have hN : (routeExtraction X).transported Y ((routeExtraction X).vacLetter ω) ∈ (𝕋).oldLetters := hl ▸ (routeExtraction X).letterOld s _ hω'
  have vM : Valid (𝕋).alphabet.dim [((routeExtraction X).vacLetter ω, true)] [u] :=
    List.Forall₂.cons (by rw [routeTable_dim_old X (routeTyping X) hM]; exact hu) List.Forall₂.nil
  have c := Cv z x [u] ((𝕋).valid_alphabet_of_old old vz) ((𝕋).valid_alphabet_of_old old vx) vM
  have cpl : ∀ (l : ℕ) (W : Word) (y : List ℕ), l ∈ (𝕋).oldLabels →
      (𝕋).alphabet.coupon l [] W y [] = (𝕋).old.coupon l [] W y [] := by
    intro l W y hl'
    have h₁ : l ≠ (𝕋).strip false := fun e => (𝕋).strip_not_old false (e ▸ hl')
    have h₂ : l ≠ (𝕋).strip true := fun e => (𝕋).strip_not_old true (e ▸ hl')
    have h₃ : l ≠ (𝕋).L.copy := fun e => (𝕋).physicalLabels.1 (e ▸ hl')
    have h₄ : l ≠ (𝕋).L.cornerP := fun e => (𝕋).physicalLabels.2.1 (e ▸ hl')
    have h₅ : l ≠ (𝕋).L.cornerQ := fun e => (𝕋).physicalLabels.2.2 (e ▸ hl')
    rw [(𝕋).alphabet_coupon_physical h₁ h₂]
    simp [physicalAlphabet, h₃, h₄, h₅]
  simp only [ReplayTable.FoldedExtraction.vacW, ReplayTable.FoldedExtraction.vacS, hl] at c
  rw [cpl _ _ _ ((𝕋).vacuaOld s ω hω)] at c
  rw [← c]
  show _ = ∑ n : Fin ((𝕋).alphabet.dim ((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω))),
    (routeExtraction X).tauG Y (some ω) (z ++ [u]) (n.val :: x) *
      (𝕋).alphabet.coupon ((routeExtraction X).vacuumOf ((routeExtraction X).transported Y
        ((routeExtraction X).vacLetter ω))) [] [((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω),
          true)] [n.val] []
  rw [Fin.sum_univ_eq_sum_range (fun n => (routeExtraction X).tauG Y (some ω) (z ++ [u]) (n :: x) *
    (𝕋).alphabet.coupon ((routeExtraction X).vacuumOf ((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω))) []
      [((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω), true)] [n] []), routeTable_dim_old X (routeTyping X) hN]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [cpl _ _ _ ((𝕋).vacuaOld s _ hω')]
  rfl

/-! ## The laws of a rotation at the kit -/

/-- **The transport of a rotation is a map of the system** at the kit (`genMap`): the bent transport of the table, read
on the wire types. -/
theorem rotWire_gen {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) :
    genMap (routeBlocks X) ((recordKit X r).transport Q (rotWire X s Q b) rotInv).src
      ((recordKit X r).transport Q (rotWire X s Q b) rotInv).tgt
      ((recordKit X r).transport Q (rotWire X s Q b) rotInv).f := by
  rw [transport_rotWire r hb Q]
  obtain ⟨hω, -⟩ := bankWire_digits hb
  refine ⟨1, (routeExtraction X).tauG (expandW (routeBlocks X).wl Q) (some ((routeBanks X).vacOf b)), ?_,
    fun y x _ _ => (one_mul _).symm⟩
  show IsSystemMap X (expandW (routeBlocks X).wl ([(rotWire X s Q b, false)] ++ Q))
    (expandW (routeBlocks X).wl (Q ++ [(b, false)])) _
  rw [expandW_rotSrc hb Q, expandW_rotTgt hb Q]
  exact isSystemMap_tauG hω _ (expandW_old (routeBlocks X) Q) (expandW_based (routeBlocks X) Q)

/-- **The transport of a rotation commutes with the passages of both colours** at the kit. -/
theorem rotWire_natural {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) :
    NaturalVal (kit (routeBlocks X)) ((recordKit X r).transport Q (rotWire X s Q b) rotInv) := by
  rw [transport_rotWire r hb Q]
  obtain ⟨hω, -⟩ := bankWire_digits hb
  intro s'
  have hS := (isSystemMap_tauG hω _ (expandW_old (routeBlocks X) Q) (expandW_based (routeBlocks X) Q)).2 s'
  rw [← expandW_rotSrc hb Q, ← expandW_rotTgt hb Q] at hS
  exact isNaturalMap_whole (dimE := (routeLetters X).dim) (wl := (routeBlocks X).wl) (n := q)
    (tableBlocksC (routeLetters X) s')
    (fun c x hx j i u v => mate_C (routeLetters X) s' x ((routeBlocks X).old c x hx) j i u v) _ _ _
    (isNaturalMap_map (routeLetters X).K.complexEmbedding hS)

/-- **The transport of a rotation carries the base vector of the carried wire across `Q`** to the constant `rotC`
times the base vector of `b` (the shape of `rotG_sends`). -/
theorem rotWire_sends {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) :
    SendsM (recordKit X r).A.dim ((recordKit X r).transport Q (rotWire X s Q b) rotInv)
      (((recordKit X r).base (rotWire X s Q b)).tensor (identVal Q))
      (NVal.smul (rotC X s Q b) ((identVal Q).tensor ((recordKit X r).base b))) := by
  obtain ⟨hω, -⟩ := bankWire_digits hb
  obtain ⟨hω', hl, hw', hv, -⟩ := rotWire_facts hb Q
  have hY := expandW_old (routeBlocks X) Q
  have hYb := expandW_based (routeBlocks X) Q
  have hwlb : (routeBlocks X).wl b = [((routeExtraction X).vacLetter ((routeBanks X).vacOf b), true)] :=
    (routeBanks X).bankWord s b hb
  have hwlw : (routeBlocks X).wl (rotWire X s Q b) = [((routeExtraction X).transported (expandW (routeBlocks X).wl Q)
      ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)), true)] := by
    rw [(routeBanks X).bankWord s _ hw', hv, hl]
  rw [transport_rotWire r hb Q]
  intro o i vo vi
  rw [recordKit_dim] at vo vi ⊢
  have vi' : Valid (kit (routeBlocks X)).dim Q i := vi
  have li : i.length = Q.length := valid_length vi'
  obtain ⟨ob, hob, hobl⟩ : ∃ ob, o.drop Q.length = [ob] ∧ ob < (kit (routeBlocks X)).dim b := by
    have v := vo.drop_append
    generalize o.drop Q.length = l at v
    rcases v with _ | ⟨hm, v⟩
    cases v
    exact ⟨_, rfl, hm⟩
  have hdb : (kit (routeBlocks X)).dim b = (routeLetters X).dim ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)) := by
    simp [kit, wholeDim, dimsOf, hwlb]
  have hdw : (kit (routeBlocks X)).dim (rotWire X s Q b) = (routeLetters X).dim ((routeExtraction X).transported
      (expandW (routeBlocks X).wl Q) ((routeExtraction X).vacLetter ((routeBanks X).vacOf b))) := by
    simp [kit, wholeDim, dimsOf, hwlw]
  have voq : Valid (kit (routeBlocks X)).dim Q (o.take Q.length) := vo.take_append
  have eT : expandI (routeLetters X).dim (routeBlocks X).wl (Q ++ [(b, false)]) o =
      expandI (routeLetters X).dim (routeBlocks X).wl Q (o.take Q.length) ++ [ob] := by
    rw [expandI_append_valid vo, hob]
    simp [expandI, wholeIdx, hwlb, dimsOf, unflat_single]
  have eS : ∀ (a : ℕ) (q : List ℕ), expandI (routeLetters X).dim (routeBlocks X).wl ([(rotWire X s Q b, false)] ++ Q)
      (a :: q) = [a] ++ expandI (routeLetters X).dim (routeBlocks X).wl Q q := by
    intro a q
    simp [expandI, wholeIdx, hwlw, dimsOf, unflat_single]
  have vacw : ∀ a : ℕ, (routeBanks X).vac (rotWire X s Q b, false) a = (routeLetters X).K.complexEmbedding
      ((𝕋).old.coupon ((routeExtraction X).vacuumOf ((routeExtraction X).transported (expandW (routeBlocks X).wl Q)
        ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)))) []
        [((routeExtraction X).transported (expandW (routeBlocks X).wl Q)
          ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)), true)] [a] []) := by
    intro a
    simp [KitBanks.vac, hwlw, hv, dimsOf, unflat_single]
  have vacb : (routeBanks X).vac (b, false) ob = (routeLetters X).K.complexEmbedding
      ((𝕋).old.coupon ((routeBanks X).vacOf b) [] [((routeExtraction X).vacLetter ((routeBanks X).vacOf b), true)]
        [ob] []) := by
    simp [KitBanks.vac, hwlb, dimsOf, unflat_single]
  -- the left side: the delta of the identity on `Q`, then the base vector of the carried wire
  have lhs : sumOver (kit (routeBlocks X)).dim ([(rotWire X s Q b, false)] ++ Q) (fun m =>
      (routeLetters X).K.complexEmbedding ((routeExtraction X).tauG (expandW (routeBlocks X).wl Q)
          (some ((routeBanks X).vacOf b))
          (expandI (routeLetters X).dim (routeBlocks X).wl (Q ++ [(b, false)]) o)
          (expandI (routeLetters X).dim (routeBlocks X).wl ([(rotWire X s Q b, false)] ++ Q) m)) *
        (((recordKit X r).base (rotWire X s Q b)).tensor (identVal Q)).f m i) =
      ∑ a : Fin ((kit (routeBlocks X)).dim (rotWire X s Q b)),
        (routeLetters X).K.complexEmbedding ((routeExtraction X).tauG (expandW (routeBlocks X).wl Q)
          (some ((routeBanks X).vacOf b))
          (expandI (routeLetters X).dim (routeBlocks X).wl Q (o.take Q.length) ++ [ob])
          ([a.val] ++ expandI (routeLetters X).dim (routeBlocks X).wl Q i)) *
        (routeBanks X).vac (rotWire X s Q b, false) a.val := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← MagicBlocks.sumOver_delta (kit (routeBlocks X)).dim Q i vi' (fun q =>
      (routeLetters X).K.complexEmbedding ((routeExtraction X).tauG (expandW (routeBlocks X).wl Q)
          (some ((routeBanks X).vacOf b))
          (expandI (routeLetters X).dim (routeBlocks X).wl Q (o.take Q.length) ++ [ob])
          ([a.val] ++ expandI (routeLetters X).dim (routeBlocks X).wl Q q)) *
        (routeBanks X).vac (rotWire X s Q b, false) a.val)]
    refine sumOver_congr _ _ fun z _ => ?_
    beta_reduce
    rw [eT, eS]
    simp only [NVal.tensor, identVal, recordKit, List.length_nil, List.take_zero, List.drop_zero,
      List.length_cons, List.take_succ_cons, List.drop_succ_cons, ↓reduceIte, List.headD_cons]
    by_cases e : z = i
    · subst e; simp
    · simp [e, Ne.symm e]
  show sumOver (kit (routeBlocks X)).dim ([(rotWire X s Q b, false)] ++ Q) _ =
    rotC X s Q b * ((if o.take Q.length = i.take Q.length then 1 else 0) *
      (if i.drop Q.length = [] then (routeBanks X).vac (b, false) ((o.drop Q.length).headD 0) else 0))
  rw [lhs]
  have e₅ : i.take Q.length = i := by rw [← li]; exact List.take_length
  have e₆ : i.drop Q.length = [] := by rw [← li]; exact List.drop_length
  rw [e₅, e₆, hob, if_pos rfl, List.headD_cons, vacb]
  simp only [vacw, ← map_mul]
  rw [← map_sum, Fin.sum_univ_eq_sum_range (fun a => (routeExtraction X).tauG (expandW (routeBlocks X).wl Q)
      (some ((routeBanks X).vacOf b))
      (expandI (routeLetters X).dim (routeBlocks X).wl Q (o.take Q.length) ++ [ob])
      ([a] ++ expandI (routeLetters X).dim (routeBlocks X).wl Q i) *
      (𝕋).old.coupon ((routeExtraction X).vacuumOf ((routeExtraction X).transported (expandW (routeBlocks X).wl Q)
        ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)))) []
        [((routeExtraction X).transported (expandW (routeBlocks X).wl Q)
          ((routeExtraction X).vacLetter ((routeBanks X).vacOf b)), true)] [a] []), hdw]
  erw [tauG_carry hω _ hY hYb _ _ (valid_expandI voq) (valid_expandI vi') ob (by have h := hobl; rw [hdb] at h; exact h)]
  have hδ : (if expandI (𝕋).old.dim (routeBlocks X).wl Q (o.take Q.length) =
      expandI (𝕋).old.dim (routeBlocks X).wl Q i then (1 : (routeLetters X).K.K) else 0) =
      if o.take Q.length = i then 1 else 0 := by
    by_cases e : o.take Q.length = i
    · rw [e]; simp
    · rw [if_neg e]
      exact if_neg fun h => e (expandI_injective (dimE := (routeLetters X).dim) voq vi' h)
  rw [hδ]
  unfold rotC
  by_cases e : o.take Q.length = i <;> simp [e]

/-- **The fixed scalar of a rotation** is the inverse of the product of the constants of the present sides. -/
theorem rotConst_eq (R L : Option ℕ) (Q : Word) :
    (recordKit X r).const (rotConst X R L Q) = ((R.elim 1 (rotC X true Q)) * (L.elim 1 (rotC X false Q)))⁻¹ := by
  have mem : ∀ b, rotScaleOf X Q b ∈ rotScales X := by
    intro b
    unfold rotScaleOf
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_transportScales X _ _)
  have memo : ∀ o : Option ℕ, o.elim 1 (rotScaleOf X Q) ∈ rotScales X := by
    intro o
    cases o with
    | none => exact List.mem_cons_self
    | some b => exact mem b
  have hc : ∀ (s : Bool) (o : Option ℕ), o.elim 1 (rotC X s Q) =
      ((routeLetters X).K.complexEmbedding (o.elim 1 (rotScaleOf X Q)))⁻¹ := by
    intro s o
    cases o with
    | none => simp
    | some b =>
      show (routeLetters X).K.complexEmbedding ((routeExtraction X).tauScale (expandW (routeBlocks X).wl Q)
        (some ((routeBanks X).vacOf b))) = ((routeLetters X).K.complexEmbedding (rotScaleOf X Q b))⁻¹
      unfold rotScaleOf ReplayTable.FoldedExtraction.tauScale
      split_ifs <;> simp [map_inv₀]
  unfold rotConst
  rw [recordConst_rotPair X r (memo R) (memo L), hc, hc, map_mul, mul_inv, inv_inv, inv_inv]

end Route

end SymPlGH.Paper.Section14RecordKit
