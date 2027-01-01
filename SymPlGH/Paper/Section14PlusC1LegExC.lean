module

public import SymPlGH.Paper.Section14PlusC1ArrCanon
public import SymPlGH.Paper.Section14PlusC1KeyP

/-!
# The kinds of the legs of a key of Rule 1 in the order of the legs, as a program (proof of Lemma 14.36)

The items of a key of Rule 1 read at the shortened code (`c1ItemsFC`) take the kinds of the legs in the order of the
legs. They are the items read at the code itself with the numbers of the front at any kinds of the positions whose
values at the positions of the legs are listed (`c1ItemsFC_eqK`, `c1TailFC_eqK`). The kinds of the legs in their order
are the parities of the pair indices of the legs (`c1KindsLP`, `c1KindsLP_kinds`), and with the number of the legs at
hidden readers and the length of the name component they form the data of the legs (`c1LegExCP`), finite at a bound
of the legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run)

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

/-! ## The items at the kinds of the positions -/

/-- The numbers of the front read at the code with any kinds of the positions and at the shortened code agree at the
corresponding positions of the legs, when the kinds of the legs in order are the values of those kinds. -/
theorem c1NumOfExC_relK {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (kinds : ℕ → Bool)
    (exC : C1LegEx Dn M) (hk : exC.1.1 = (c1LegPosE a.1 a.2).map kinds) (l : Fin r') :
    List.Forall₂ (fun p p' => c1NumOfE X r₁ r₂ exC.2.2 kinds (c1LegPosE a.1 a.2) exC.2.1 l p =
        c1NumOfExC X r₁ r₂ a exC l p')
      (c1LegPosE a.1 a.2) (c1LegPosE (a.1.map (arrItemCanon (𝐓𝐋𝐔).σ)) a.2) := by
  have hlen : (c1LegPosE a.1 a.2).length = (c1LegPosE (a.1.map (arrItemCanon (𝐓𝐋𝐔).σ)) a.2).length :=
    (c1LegPosE_canon_length (𝐓𝐋𝐔).σ a.1 a.2).symm
  have hnd' : (c1LegPosE (a.1.map (arrItemCanon (𝐓𝐋𝐔).σ)) a.2).Nodup := c1LegPosE_nodup _ _
  have hK : List.Forall₂ (fun p p' => kinds p =
      exC.1.1.getD ((c1LegPosE (a.1.map (arrItemCanon (𝐓𝐋𝐔).σ)) a.2).idxOf p') false)
      (c1LegPosE a.1 a.2) (c1LegPosE (a.1.map (arrItemCanon (𝐓𝐋𝐔).σ)) a.2) := by
    rw [List.forall₂_iff_get]
    refine ⟨hlen, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem]
    rw [hnd'.idxOf_getElem, hk]
    simp [List.getD_eq_getElem?_getD, h1]
  have hR := c1LegRank_rel _ _ hK (c1LegPosE_nodup _ _) hnd'
  refine (forall₂_and_of hK hR).imp fun p p' h => ?_
  unfold c1NumOfExC
  exact c1NumOfE_congr X r₁ r₂ _ _ _ _ _ _ l h.1 h.2

/-- **The items read at the shortened code are the items read at the code** with the numbers of the front at any kinds
of the positions whose values at the positions of the legs are the kinds listed. -/
theorem c1ItemsFC_eqK {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (kinds : ℕ → Bool)
    (exC : C1LegEx Dn M) (hk : exC.1.1 = (c1LegPosE a.1 a.2).map kinds) (ρ : Equiv.Perm 𝐕) (l : Fin r') :
    c1ItemsFC X r₁ r₂ a exC ρ l = c1ItemsE (M := 𝐌) (S := 𝐄) (𝐓𝐋𝐔) a.1 a.2
      (c1NumOfE X r₁ r₂ exC.2.2 kinds (c1LegPosE a.1 a.2) exC.2.1 l) :=
  c1ItemsE_canon (𝐓𝐋𝐔) a.1 a.2 _ _ (c1NumOfExC_relK X r₁ r₂ a kinds exC hk l)

/-- **The last leg read at the shortened code is the last leg read at the code** with the numbers of the front at any
kinds of the positions whose values at the positions of the legs are the kinds listed. -/
theorem c1TailFC_eqK {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (kinds : ℕ → Bool)
    (exC : C1LegEx Dn M) (hk : exC.1.1 = (c1LegPosE a.1 a.2).map kinds) (ρ : Equiv.Perm 𝐕) (l : Fin r') :
    c1TailFC X r₁ r₂ a exC ρ l = c1TailE (R := plusTDatum X (routeTyping X) (concExtra X)) (S := 𝐄) a.1 a.2
      (c1NumOfE X r₁ r₂ exC.2.2 kinds (c1LegPosE a.1 a.2) exC.2.1 l) :=
  c1TailE_canon (𝐓𝐋𝐔) a.1 a.2 _ _ (c1NumOfExC_relK X r₁ r₂ a kinds exC hk l)

/-! ## The kinds of the legs in their order, as a program -/

section LegData

variable {J : Type} {eJ : BitEncoding J} (tiP js' : Program J (List ℕ) eJ (listBitEncoding NB))

/-- **The kinds of the legs in their order**: a variable at an odd pair index. -/
def c1KindsLP : Program J (List Bool) eJ (listBitEncoding BB) :=
  mapWithProgram tiP (isNatProgram (c1Mod2P (entProgram NB)) 1)

theorem c1KindsLP_run (y : J) : (c1KindsLP tiP).run y = (tiP.run y).map fun i => i % 2 == 1 := by
  simp only [c1KindsLP, mapWithProgram_run, isNatProgram_run, c1Mod2P_run, entProgram_run]
  refine List.map_congr_left fun i _ => ?_
  exact c1dec_beq (i % 2) 1

/-- **The kinds of the legs in their order are the kinds at the positions of the legs**, at the pair indices `τ` of
the legs. -/
theorem c1KindsLP_kinds (legPos : List ℕ) (τ : ℕ → ℕ) (y : J) (hti : tiP.run y = legPos.map τ) :
    (c1KindsLP tiP).run y = legPos.map fun m => τ m % 2 == 1 := by
  rw [c1KindsLP_run, hti, List.map_map]
  rfl

/-- **The data of the legs of a key of Rule 1 with the kinds in the order of the legs**, as a program. -/
def c1LegExCP (Dn M : ℕ) : Program J (C1LegEx Dn M) eJ (finTypeBits _) :=
  c1LegExP Dn M (c1KindsLP tiP) (c1NTP tiP) (c1LenP tiP js')

theorem c1LegExCP_run (Dn M : ℕ) (y : J) (hk : (tiP.run y).length ≤ Dn)
    (hT : ((tiP.run y).filter fun i => i % 2 == 0).length ≤ M) (hl : (tiP.run y).length + (js'.run y).length ≤ M) :
    ((c1LegExCP tiP js' Dn M).run y).1.1 = (tiP.run y).map (fun i => i % 2 == 1) ∧
      ((c1LegExCP tiP js' Dn M).run y).2.1.1 = ((tiP.run y).filter fun i => i % 2 == 0).length ∧
      ((c1LegExCP tiP js' Dn M).run y).2.2.1 = (tiP.run y).length + (js'.run y).length := by
  have hk' : ((c1KindsLP tiP).run y).length ≤ Dn := by rw [c1KindsLP_run, List.length_map]; exact hk
  have hT' : (c1NTP tiP).run y ≤ M := by rw [c1NTP_run]; exact hT
  have hl' : (c1LenP tiP js').run y ≤ M := by rw [c1LenP_run]; exact hl
  rw [c1LegExCP, c1LegExP_run Dn M _ _ _ y hk' hT' hl']
  exact ⟨c1KindsLP_run tiP y, c1NTP_run tiP y, c1LenP_run tiP js' y⟩

end LegData

end SymPlGH.Paper.Section14Record
