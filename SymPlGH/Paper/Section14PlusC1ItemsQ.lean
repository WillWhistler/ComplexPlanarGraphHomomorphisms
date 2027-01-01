module

public import SymPlGH.Paper.Section14PlusC1ArrCanon
public import SymPlGH.Paper.Section14PlusC1NumQ1

/-! # Rule 1 items and last leg with the occurrence and sort decoder

The position passed to the decoder is the rank of the leg in the list of legs. Shortening the
arrangement preserves these ranks even though the absolute front positions change.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

open SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The multiplication lines of the expansion. -/
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
/-- The class variants. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The untyped datum of the expansion. -/
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The signature with mirrors. -/
local notation "𝐄" => (𝐔).withMirrors.signature
/-- The readers. -/
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)

/-- Positions in the occurrence list, with their sorts, the atom count, the name count and
the offset of the names of the starts. -/
abbrev C1LegExQ (Dn Kp M : ℕ) : Type :=
  BoundedList (Fin (M + 1) × (𝐓𝐃).sorts) Dn × Fin (Kp + 1) × Fin (M + 1) × Fin (M + 1)

variable {Dn Kp M r' : ℕ}

def c1LegExQ_val (e : C1LegExQ X Dn Kp M) : List (ℕ × (𝐓𝐃).sorts) × ℕ × ℕ × ℕ :=
  (e.1.1.map (fun u => (u.1.val, u.2)), e.2.1.val, e.2.2.1.val, e.2.2.2.val)

variable (r₁ r₂ : ℕ) (s₀ : (𝐓𝐃).sorts)

/-- The front numbers of a local label at the legs of the shortened arrangement. -/
def c1NumOfExQ (a : ArrCode (𝐔).letters) (e : C1LegExQ X Dn Kp M) (l : Fin r') :
    ℕ → ∀ x, Fin ((𝐫𝐝) x) :=
  let d := c1LegExQ_val X e
  c1NumOfQ X r₁ r₂ d.2.1 d.2.2.1 d.2.2.2 (c1LegPosE (arrCanon (𝐓𝐋𝐔).σ a).1 a.2) d.1 s₀ l

def c1ItemsFQ (a : ArrCode (𝐔).letters) (e : C1LegExQ X Dn Kp M)
    (_ : Equiv.Perm 𝐕) (l : Fin r') : List (C1RItem 𝐄 (𝐓𝐃).Perms (𝐫𝐝) (Equiv.Perm 𝐕) (𝐌).blocks) :=
  c1ItemsE (M := 𝐌) (S := 𝐄) (𝐓𝐋𝐔) (arrCanon (𝐓𝐋𝐔).σ a).1 a.2 (c1NumOfExQ X r₁ r₂ s₀ a e l)

def c1TailFQ (a : ArrCode (𝐔).letters) (e : C1LegExQ X Dn Kp M)
    (_ : Equiv.Perm 𝐕) (l : Fin r') : C1RTail 𝐄 (𝐓𝐃).Perms (𝐫𝐝) :=
  c1TailE (R := 𝐓𝐃) (S := 𝐄) (arrCanon (𝐓𝐋𝐔).σ a).1 a.2 (c1NumOfExQ X r₁ r₂ s₀ a e l)

/-- At corresponding positions of the legs the two lists have the same index. -/
theorem c1NumOfExQ_rel (a : ArrCode (𝐔).letters) (e : C1LegExQ X Dn Kp M)
    {ks : List (ℕ × (𝐓𝐃).sorts)} {nA nN P1 : ℕ} (he : c1LegExQ_val X e = (ks, nA, nN, P1)) (l : Fin r') :
    List.Forall₂ (fun p p' => c1NumOfQ X r₁ r₂ nA nN P1 (c1LegPosE a.1 a.2) ks s₀ l p =
        c1NumOfExQ X r₁ r₂ s₀ a e l p')
      (c1LegPosE a.1 a.2) (c1LegPosE (a.1.map (arrItemCanon (𝐓𝐋𝐔).σ)) a.2) := by
  rw [List.forall₂_iff_get]
  refine ⟨(c1LegPosE_canon_length (𝐓𝐋𝐔).σ a.1 a.2).symm, fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, c1NumOfExQ, he, arrCanon]
  funext b
  unfold c1NumOfQ
  rw [(c1LegPosE_nodup _ _).idxOf_getElem, (c1LegPosE_nodup _ _).idxOf_getElem]

theorem c1ItemsFQ_eqK (a : ArrCode (𝐔).letters) (e : C1LegExQ X Dn Kp M)
    {ks : List (ℕ × (𝐓𝐃).sorts)} {nA nN P1 : ℕ} (he : c1LegExQ_val X e = (ks, nA, nN, P1))
    (ρ : Equiv.Perm 𝐕) :
    (c1ItemsFQ X r₁ r₂ s₀ a e ρ : Fin r' → _) = fun l =>
      c1ItemsE (M := 𝐌) (S := 𝐄) (𝐓𝐋𝐔) a.1 a.2 (c1NumOfQ X r₁ r₂ nA nN P1 (c1LegPosE a.1 a.2) ks s₀ l) :=
  funext fun l => c1ItemsE_canon (𝐓𝐋𝐔) a.1 a.2 _ _ (c1NumOfExQ_rel X r₁ r₂ s₀ a e he l)

theorem c1TailFQ_eqK (a : ArrCode (𝐔).letters) (e : C1LegExQ X Dn Kp M)
    {ks : List (ℕ × (𝐓𝐃).sorts)} {nA nN P1 : ℕ} (he : c1LegExQ_val X e = (ks, nA, nN, P1))
    (ρ : Equiv.Perm 𝐕) :
    (c1TailFQ X r₁ r₂ s₀ a e ρ : Fin r' → _) = fun l =>
      c1TailE (R := 𝐓𝐃) (S := 𝐄) a.1 a.2 (c1NumOfQ X r₁ r₂ nA nN P1 (c1LegPosE a.1 a.2) ks s₀ l) :=
  funext fun l => c1TailE_canon (𝐓𝐋𝐔) a.1 a.2 _ _ (c1NumOfExQ_rel X r₁ r₂ s₀ a e he l)

theorem c1ItemsFQ_hI (a : ArrCode (𝐔).letters) (e : C1LegExQ X Dn Kp M) (ρ : Equiv.Perm 𝐕) :
    (c1ItemsFQ X r₁ r₂ s₀ (arrCanon (𝐓𝐋𝐔).σ a) e ρ : Fin r' → _) = c1ItemsFQ X r₁ r₂ s₀ a e ρ := by
  unfold c1ItemsFQ c1NumOfExQ
  rw [arrCanon_idem]
  rfl

theorem c1TailFQ_hT (a : ArrCode (𝐔).letters) (e : C1LegExQ X Dn Kp M) (ρ : Equiv.Perm 𝐕) :
    (c1TailFQ X r₁ r₂ s₀ (arrCanon (𝐓𝐋𝐔).σ a) e ρ : Fin r' → _) = c1TailFQ X r₁ r₂ s₀ a e ρ := by
  unfold c1TailFQ c1NumOfExQ
  rw [arrCanon_idem]
  rfl


end SymPlGH.Paper.Section14Record
