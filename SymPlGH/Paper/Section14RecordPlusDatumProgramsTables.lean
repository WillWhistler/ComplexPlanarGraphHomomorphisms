module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramPorts
public import SymPlGH.Paper.Section14RecordPlusDatumTransportLaws
public import SymPlGH.Paper.Section14RecordProgramRotTablesP
public import SymPlGH.Paper.Section14RecordKitFinite
public import SymPlGH.Even.Direct.Route.RouteStatePrograms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The finite tables of the catalogue at the matrix of the datum, as programs (Section 14.10)

At the matrix of the datum the catalogue reads finitely many things: the strings of the wire types are empty from a
fixed number on (`routeWl_eq_nil`), so the spelled letters are a finite table (`datumWlP`); the sides and the bank
letters are memberships in fixed lists (`datumSideP`, `datumBankP`); the letter of the datum of a letter is its name
in its orientation (`datumLetterOfP`); the listed readouts and the inclusions of the bank wires are tables on the
listed readouts and the bank wires, and empty elsewhere (`datumReadoutP`, `datumInclusionP`, `datumInclusionAdjP`).

A coupon named by a key and two words is a table on the keys of the datum (`keyAt_table`, `oldAt_table`): a key
read off a finite descriptor by a map with a left inverse is in the catalogue at the words only where the descriptor
and the words are those of one of the finitely many keys of the datum.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run
  flatMapWithProgram flatMapWithProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run isNatProgram isNatProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## Coupons named by keys, as tables -/

section Keys

variable (R : RouteTyping) (ex : List PlusKey) {δ : Type} [DecidableEq δ]

/-- The descriptors and words of the keys of the datum read off by `g` whose key is `K` of the descriptor. -/
def keyKeys (K : δ → PlusKey) (g : PlusKey → δ) : List (δ × (Word × Word)) :=
  (plusKeysAt X R ex).filterMap fun k =>
    if K (g k) = k then some (g k, plusWords (routeTable X R) (routeKeyData X R) k) else none

/-- **The coupon named by the key of a descriptor and two words**, a table on the keys of the datum. -/
def keyTabP (K : δ → PlusKey) (g : PlusKey → δ) (eδ : BitEncoding δ) :
    Program (δ × (Word × Word)) (Option ℕ) (prodBitEncoding eδ (prodBitEncoding WB WB)) (optionBitEncoding NB) :=
  fixedFiniteValueTableProgram (prodBitEncoding eδ (prodBitEncoding WB WB)) (optionBitEncoding NB)
    (keyKeys X R ex K g) (fun p => (keyAt X R ex (K p.1) p.2.1 p.2.2).map Fin.val) none

/-- **A coupon named by a key and two words is a table on the keys of the datum**: the key `K d` of a descriptor `d`,
`g` a left inverse of `K`. -/
theorem keyAt_table (K : δ → PlusKey) (g : PlusKey → δ) (hg : ∀ d, g (K d) = d) (eδ : BitEncoding δ)
    (d : δ) (u v : Word) :
    (keyTabP X R ex K g eδ).run (d, (u, v)) = (keyAt X R ex (K d) u v).map Fin.val := by
  refine fixedTable_run _ _ _ _ _ (fun p hp => ?_) (d, (u, v))
  obtain ⟨d', u', v'⟩ := p
  unfold keyAt
  split_ifs with h
  · exfalso
    apply hp
    refine List.mem_filterMap.mpr ⟨K d', h.1, ?_⟩
    simp only [hg, ↓reduceIte, h.2]
  · rfl

/-- The descriptors and words of the keys of the route catalogue read off by `g` whose key is `K` of the
descriptor. -/
def oldKeys (K : δ → CouponKey) (g : CouponKey → δ) : List (δ × (Word × Word)) :=
  ((routeKeyData X R).keys (T := routeTable X R)).filterMap fun k =>
    if K (g k) = k then some (g k, (routeKeyData X R).words (T := routeTable X R) k) else none

/-- **The coupon of the route named by the key of a descriptor and two words**, a table on the keys of the route. -/
def oldTabP (K : δ → CouponKey) (g : CouponKey → δ) (eδ : BitEncoding δ) :
    Program (δ × (Word × Word)) (Option ℕ) (prodBitEncoding eδ (prodBitEncoding WB WB)) (optionBitEncoding NB) :=
  fixedFiniteValueTableProgram (prodBitEncoding eδ (prodBitEncoding WB WB)) (optionBitEncoding NB)
    (oldKeys X R K g) (fun p => (oldAt X R ex (K p.1) p.2.1 p.2.2).map Fin.val) none

/-- **A coupon of the route named by a key and two words is a table on the keys of the route.** -/
theorem oldAt_table (K : δ → CouponKey) (g : CouponKey → δ) (hg : ∀ d, g (K d) = d) (eδ : BitEncoding δ)
    (d : δ) (u v : Word) :
    (oldTabP X R ex K g eδ).run (d, (u, v)) = (oldAt X R ex (K d) u v).map Fin.val := by
  refine fixedTable_run _ _ _ _ _ (fun p hp => ?_) (d, (u, v))
  obtain ⟨d', u', v'⟩ := p
  unfold oldAt
  split_ifs with h
  · exfalso
    apply hp
    refine List.mem_filterMap.mpr ⟨K d', h.1, ?_⟩
    simp only [hg, ↓reduceIte, h.2]
  · rfl

end Keys

/-! ## The spelled letters and words -/

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)

/-- **The spelled string of a letter at the matrix of the datum**, a finite table. -/
def datumWlP : Program Letter Word PB WB :=
  fixedFiniteValueTableProgram PB WB (letterKeys X) (flatLetter (routeBlocks X).wl) []

theorem datumWlP_run (a : Letter) : (datumWlP X).run a = flatLetter (routeBlocks X).wl a := by
  refine fixedTable_run _ _ _ _ _ (fun k hk => ?_) a
  rcases k with ⟨c, o⟩
  have hc : (routeBlocks X).nb ≤ c := by
    by_contra hc
    apply hk
    simp only [letterKeys, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false]
    exact ⟨c, by omega, by cases o <;> simp⟩
  have h := routeWl_eq_nil X hc
  cases o <;> simp [flatLetter, h, WordNode.dualWord]

section Words

variable {I : Type} {eI : BitEncoding I}

/-- **The spelled word of a word**, as a program. -/
def datumFlatWordP (w : Program I Word eI WB) : Program I Word eI WB :=
  flatMapWithProgram w ((datumWlP X).comp (entProgram PB))

@[simp] theorem datumFlatWordP_run (w : Program I Word eI WB) (i : I) :
    (datumFlatWordP X w).run i = flatWord (routeBlocks X).wl (w.run i) := by
  simp [datumFlatWordP, datumWlP_run, flatWord]

end Words

/-- **The current of a wire type** (the first letter of its string), a finite table. -/
def datumWireCurrentP : Program ℕ ℕ NB NB :=
  fixedFiniteValueTableProgram NB NB (List.range (routeBlocks X).nb) (wireCurrent X (routeBlocks X)) 0

theorem datumWireCurrentP_run (w : ℕ) : (datumWireCurrentP X).run w = wireCurrent X (routeBlocks X) w := by
  refine fixedTable_run _ _ _ _ _ (fun k hk => ?_) w
  have hc : (routeBlocks X).nb ≤ k := by simpa using hk
  simp [wireCurrent, routeWl_eq_nil X hc]

/-! ## Sides, bank letters and letters of the datum -/

/-- **The side of a letter**: whether its wire type is a bank wire of the right side. -/
def datumSideP : Program Letter Bool PB BB :=
  (memNatProgram ((routeBanks X).banks true)).comp (projectFirst NB BB)

theorem datumSideP_run (a : Letter) :
    (datumSideP X).run a = (plusCatalogue X (routeBlocks X) (routeBanks X)).side a := by
  simp [datumSideP, plusCatalogue]

/-- **Whether a current is a bank letter.** -/
def datumBankP : Program ℕ Bool NB BB := memNatProgram (routeLetters X).bankLetterList

theorem datumBankP_run (M : ℕ) :
    (datumBankP X).run M = @decide ((plusCatalogue X (routeBlocks X) (routeBanks X)).bank M)
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).bank_dec M) := by
  rw [datumBankP, memNatProgram_run]
  congr

/-- The number of the name of a current among the names of the route, `0` for a number that is no name. -/
def datumNameIdxP : Program ℕ ℕ NB NB :=
  fixedFiniteValueTableProgram NB NB (κR).names
    (fun n => if (κR).names.idxOf n < (κR).names.length then (κR).names.idxOf n else 0) 0

theorem datumNameIdxP_run (n : ℕ) :
    (datumNameIdxP X).run n = if (κR).names.idxOf n < (κR).names.length then (κR).names.idxOf n else 0 :=
  fixedTable_run _ _ _ _ _ (fun k hk => by simp [List.idxOf_eq_length hk]) n

/-- **The letter of the datum of a letter**: its name in its orientation. -/
def datumLetterOfP : Program Letter ℕ PB NB :=
  addP (natMulProgram (natProgram 2) ((datumNameIdxP X).comp (projectFirst NB BB)))
    (ifProgram (projectSecond NB BB) (natProgram 1) (natProgram 0))

theorem datumLetterOfP_run (a : Letter) :
    (datumLetterOfP X).run a = ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf a).val := by
  show _ = ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo a).val
  rcases a with ⟨n, o⟩
  simp only [datumLetterOfP, addP_run, natMulProgram_run, natProgram_run, Program.comp_run, projectFirst_run, ifProgram_run,
    projectSecond_run, datumNameIdxP_run, EvenDatumCore.lo, nameLetter, EvenDatumCore.nameIdx]
  split_ifs <;> rfl

/-! ## The listed readouts -/

/-- **The wire type of a listed readout**, by arithmetic. -/
def datumReadoutWireP : Program (Bool × ℕ) Letter (prodBitEncoding BB NB) PB :=
  let d : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB := projectSecond BB NB
  let h : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB := divTwo.comp d
  let sb : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB := ifProgram (projectFirst BB NB) (natProgram 1) (natProgram 0)
  (addP (natMulProgram (natProgram 4) (addP (natMulProgram (natProgram 2) h) sb))
    (ifProgram (isNatProgram (subP d (natMulProgram (natProgram 2) h)) 0) (natProgram 1) (natProgram 2))).fanout
    (constant _ BB false)

theorem datumReadoutWireP_run (s : Bool) (d : ℕ) :
    datumReadoutWireP.run (s, d) = (plusCatalogue X (routeBlocks X) (routeBanks X)).readoutWire s d := by
  show _ = ((routeBlocks X).block s d, false)
  simp only [datumReadoutWireP, Program.fanout_run, addP_run, natMulProgram_run, natProgram_run, Program.comp_run,
    divTwo_run, projectSecond_run, ifProgram_run, projectFirst_run, isNatProgram_run, subP_run, constant_run]
  show (_, false) = (if d % 2 = 0 then zBlock s (d / 2) else bankBlock s (d / 2), false)
  congr 1
  unfold zBlock bankBlock
  by_cases h : d % 2 = 0
  · have : d - 2 * (d / 2) = 0 := by omega
    simp [this, h]
    cases s <;> rfl
  · have : d - 2 * (d / 2) ≠ 0 := by omega
    simp [this, h]
    cases s <;> rfl

theorem routeWl_block_ne {s : Bool} {d : ℕ} (hd : d ∈ (routeBlocks X).decs s) :
    (routeBlocks X).wl ((routeBlocks X).block s d) ≠ [] := by
  show routeWl X (if d % 2 = 0 then zBlock s (d / 2) else bankBlock s (d / 2)) ≠ []
  rcases mem_routeDecs X hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [h₁, ↓reduceIte, routeWl_z h₂]
    exact (routeEnt X).zwordNe s _ h₂
  · simp only [show ¬ d % 2 = 0 by omega, ↓reduceIte, routeWl_bank h₂]
    simp

theorem mem_decs_of_wl_ne {s : Bool} {d : ℕ} (h : (routeBlocks X).wl ((routeBlocks X).block s d) ≠ []) :
    d ∈ (routeBlocks X).decs s := by
  change routeWl X (if d % 2 = 0 then zBlock s (d / 2) else bankBlock s (d / 2)) ≠ [] at h
  show d ∈ routeDecs X s
  unfold routeDecs
  by_cases hp : d % 2 = 0
  · simp only [hp, ↓reduceIte] at h
    obtain ⟨a, b, c⟩ := zBlock_digits s (d / 2)
    have hn : d / 2 < (routeEnt X).fieldCount s := by
      by_contra hn
      apply h
      simp [routeWl, a, b, c, hn]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨d / 2, List.mem_range.mpr hn, by omega⟩)
  · simp only [hp, ↓reduceIte] at h
    obtain ⟨a, b, c⟩ := bankBlock_digits s (d / 2)
    have hω : d / 2 ∈ (𝕋).vacua s := by
      by_contra hω
      apply h
      simp [routeWl, a, b, c, hω]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨d / 2, hω, by omega⟩)

/-- A key of the datum that is the key of a listed readout is one of the further keys of the kit. -/
theorem flip_mem_kitExtra {l n : ℕ} {w : Word}
    (h : PlusKey.flip l w n ∈ plusKeysAt X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) :
    PlusKey.flip l w n ∈ kitExtra X (routeBlocks X) (routeBanks X) := by
  rcases List.mem_append.1 h with h | h
  · exfalso
    simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · simp at h
    · simp at h
    · simp at h
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h
      split at hk <;> simp at hk
  · exact h

theorem readout_none {s : Bool} {d : ℕ} (hd : d ∉ (routeBlocks X).decs s) :
    (plusCatalogue X (routeBlocks X) (routeBanks X)).readout s d = none := by
  simp only [plusCatalogue]
  unfold keyAt
  refine dif_neg ?_
  rintro ⟨hk, -⟩
  have h := flip_mem_kitExtra X hk
  unfold kitExtra at h
  rcases List.mem_append.1 h with h | h
  · exfalso
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨c, -, h⟩ := List.mem_flatMap.1 h
          obtain ⟨o, -, h⟩ := List.mem_flatMap.1 h
          obtain ⟨b, -, h⟩ := List.mem_flatMap.1 h
          obtain ⟨inv, -, h⟩ := List.mem_map.1 h
          simp [transportKey, readoutKey] at h
        · obtain ⟨s', -, h⟩ := List.mem_flatMap.1 h
          obtain ⟨b, -, h⟩ := List.mem_flatMap.1 h
          obtain ⟨adj, -, h⟩ := List.mem_flatMap.1 h
          simp [closureKey, closureKeyU, readoutKey] at h
      · unfold entKeys at h
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at h
        rcases h with (⟨_, -, _, -, h | h⟩ | ⟨_, -, _, -, h | h⟩) | h | h <;> simp [readoutKey, entKey] at h
    · unfold gatherKeys at h
      obtain ⟨_, -, h⟩ := List.mem_flatMap.1 h
      obtain ⟨_, -, h⟩ := List.mem_flatMap.1 h
      obtain ⟨_, -, h⟩ := List.mem_flatMap.1 h
      obtain ⟨_, -, h⟩ := List.mem_map.1 h
      simp [gatherKey, readoutKey] at h
  · rcases List.mem_append.1 h with h | h
    · exfalso
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> simp [readoutKey, unitKey] at h
    · obtain ⟨s', -, h⟩ := List.mem_flatMap.1 h
      obtain ⟨d', hd', h⟩ := List.mem_map.1 h
      simp only [readoutKey, PlusKey.flip.injEq] at h
      obtain ⟨-, hw, hn⟩ := h
      apply hd
      apply mem_decs_of_wl_ne X
      intro h0
      rw [h0] at hn
      have := routeWl_block_ne X hd'
      have h1 := congrArg List.length hw
      simp only [List.length_append, List.length_singleton] at h1
      exact this (List.length_eq_zero_iff.mp (by omega))

/-- The listed readouts of both sides. -/
def readoutTableKeys : List (Bool × ℕ) := [false, true].flatMap fun s => ((routeBlocks X).decs s).map (s, ·)

/-- **The coupon of a listed readout**, a table on the listed readouts. -/
def datumReadoutP : Program (Bool × ℕ) (Option ℕ) (prodBitEncoding BB NB) (optionBitEncoding NB) :=
  fixedFiniteValueTableProgram (prodBitEncoding BB NB) (optionBitEncoding NB) (readoutTableKeys X)
    (fun p => ((plusCatalogue X (routeBlocks X) (routeBanks X)).readout p.1 p.2).map Fin.val) none

theorem datumReadoutP_run (s : Bool) (d : ℕ) :
    (datumReadoutP X).run (s, d) = ((plusCatalogue X (routeBlocks X) (routeBanks X)).readout s d).map Fin.val := by
  refine fixedTable_run _ _ _ _ _ (fun p hp => ?_) (s, d)
  obtain ⟨s', d'⟩ := p
  have hd : d' ∉ (routeBlocks X).decs s' := fun hd => hp (List.mem_flatMap.mpr ⟨s', by cases s' <;> simp,
    List.mem_map.mpr ⟨d', hd, rfl⟩⟩)
  simp only [readout_none X hd, Option.map_none]

/-! ## The inclusions of the bank wires -/

/-- The bank wires of both sides in both orientations. -/
def bankLetterKeys : List (Bool × Letter) :=
  [false, true].flatMap fun s => ((routeBanks X).banks s).flatMap fun b => [(s, (b, false)), (s, (b, true))]

theorem mem_bankLetterKeys {s : Bool} {w : Letter} (h : w.1 ∈ (routeBanks X).banks s) :
    (s, w) ∈ bankLetterKeys X := by
  obtain ⟨b, o⟩ := w
  refine List.mem_flatMap.mpr ⟨s, by cases s <;> simp, List.mem_flatMap.mpr ⟨b, h, ?_⟩⟩
  cases o <;> simp

/-- **The inclusion of a bank wire into the matrices of the colour wire of a side**, a table on the bank wires. -/
def datumInclusionP : Program (Bool × Letter) (Option ℕ) (prodBitEncoding BB PB) (optionBitEncoding NB) :=
  fixedFiniteValueTableProgram (prodBitEncoding BB PB) (optionBitEncoding NB) (bankLetterKeys X)
    (fun p => ((plusCatalogue X (routeBlocks X) (routeBanks X)).inclusion p.1 p.2).map Fin.val) none

theorem datumInclusionP_run (s : Bool) (a : Letter) :
    (datumInclusionP X).run (s, a) =
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).inclusion s a).map Fin.val := by
  refine fixedTable_run _ _ _ _ _ (fun p hp => ?_) (s, a)
  obtain ⟨s', w⟩ := p
  have hb : w.1 ∉ (routeBanks X).banks s' := fun hb => hp (mem_bankLetterKeys X hb)
  simp only [plusCatalogue, hb, ↓reduceIte, Option.map_none]

/-- **The adjoint of the inclusion of a bank wire**, a table on the bank wires. -/
def datumInclusionAdjP : Program (Bool × Letter) (Option ℕ) (prodBitEncoding BB PB) (optionBitEncoding NB) :=
  fixedFiniteValueTableProgram (prodBitEncoding BB PB) (optionBitEncoding NB) (bankLetterKeys X)
    (fun p => ((plusCatalogue X (routeBlocks X) (routeBanks X)).inclusionAdj p.1 p.2).map Fin.val) none

theorem datumInclusionAdjP_run (s : Bool) (a : Letter) :
    (datumInclusionAdjP X).run (s, a) =
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).inclusionAdj s a).map Fin.val := by
  refine fixedTable_run _ _ _ _ _ (fun p hp => ?_) (s, a)
  obtain ⟨s', w⟩ := p
  have hb : w.1 ∉ (routeBanks X).banks s' := fun hb => hp (mem_bankLetterKeys X hb)
  simp only [plusCatalogue, hb, ↓reduceIte, Option.map_none]

end SymPlGH.Paper.Section14Record
