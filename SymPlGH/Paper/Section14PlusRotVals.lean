module

public import SymPlGH.Paper.Section14PlusRotValsBase
public import SymPlGH.Paper.Section14PlusWrapRotNilVal

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
/-- The read cups of the letters with mirrors. -/
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
variable
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))

local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐋𝐰" Y => bandLeftW (𝐥𝐨) Y
local notation "𝐑𝐝" Y => bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y
local notation "𝐘𝐍" Y => wrapYE (Expr.id (S := (𝐔).signature) []) (bandCupE (𝐫𝐜) Y) (idsE (𝐋𝐰 Y)) (idsE (𝐑𝐝 Y))

local notation "𝐗" => plusX X (routeTyping X) (concExtra X)

set_option maxHeartbeats 5000000 in
/-- Both reader coordinates of each cup of a rotation with empty port
read the number at the corresponding right end. -/
theorem plusRotNil_cupVals {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hpair : PlusPairings (concreteCat X) r₀.program Δ)
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hone : PlusOneStart X ws c) (hlink : PlusTurnsLinkedOn X r₀ ws c)
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃} {Xs : List Letter} (hk : k.1 = .wrap [] Xs chi da)
    (hfr : ∀ (k' : PlusDiscKey X) (z' : t.Tuple), frZ r₀ t k' z' =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k'.2.1) z')
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
    (chiE : Expr (𝐔).signature ([] ++ (𝐋𝐰 Xs)) ((𝐋𝐰 Xs) ++ []))
    (h₁ : ([] ++ (𝐋𝐰 Xs)) ++ (𝐑𝐝 Xs) = [] ++ bandCupW (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Xs)
    (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) ((𝐘𝐍 Xs) chiE ed h₁)) (W : List (Fin (𝐔).letters)) (o : ℕ)
    (hed : CExpr.expandVars (𝐗) ws (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd))
    (hD : DiscAt (𝐓𝐋𝐔).σ ((𝐘𝐍 Xs) chiE ed h₁) lab 1 t.E (plusRootLab ws t.hE (plusHidOn X r₀ t)) k.2.1 W o
        (leftLift (𝐓𝐋𝐔).σ W 1))
    (ν : Expr.Labels 𝐏 (𝐫𝐝) (bandCupE (plusBandRC X (routeTyping X) (concExtra X)) Xs))
    (hcups : HEq ν ((𝐔).labelsToMirrors (bandCupE (𝐫𝐜) Xs) (lab z).2.1.2.2)) :
    ∀ (i : ℕ) (a : Letter), Xs[i]? = some a →
      (bandCupLetterVals (plusBandRC X (routeTyping X) (concExtra X)) Xs ν i).getD 10 0 =
        (frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - i)) (𝐥𝐨 (dualLetter a))).val ∧
      (bandCupLetterVals (plusBandRC X (routeTyping X) (concExtra X)) Xs ν i).getD 13 0 =
        (frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - i)) (𝐥𝐨 (dualLetter a))).val := by
  cases Xs with
  | nil => simp
  | cons x xs =>
    have hold : ∀ a ∈ x :: xs, a.1 ∈ (concreteCat X).oldNames := by
      intro a ha
      rw [hk] at hfold
      exact hfold a (List.mem_append_left _ ha)
    have hY : ∀ a ∈ x :: xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters :=
      fun a ha => ⟨mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha)),
        mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha))⟩
    obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_plusDiscList hmem)
    have hsχ : (Δ.term (𝐊 r₀)).sub (k.2.1 ++ [Step.compR, Step.compL, Step.tens_l]) = some chi := by
      rw [sub_path hsub, hk]
      simp [Disc.term, Term.sub]
    have hpχ := compressedSub_flatten (Cat := concreteCat X) (ws := r₀.program) hsχ
    rw [← hc] at hpχ
    have hB : DiscAt (𝐓𝐋𝐔).σ chiE (fun u => (castSourceLabInv h₁ _ (lab u).2.2).2.1.2.1)
        (leftLift (𝐓𝐋𝐔).σ W 1) ((𝐘𝐍 (x :: xs)) chiE ed h₁) lab
        [Step.compR, Step.compL, Step.tens_l] _ _ _ :=
      DiscAt.compR (discAt_castSrc _ _ _ (DiscAt.compL (DiscAt.tensL (DiscAt.here _))))
    obtain ⟨pχ,hχ⟩ := compressedSub_expandVars_discAt t.hE hpχ (DiscAt.trans hB hD)
    have hC := plus_cupPorts_expand X (routeTyping X) (concExtra X) (concreteCat X) r₀.program
      (x :: xs) (List.cons_ne_nil _ _) (fun a ha => (hY a ha).1)
    have hP := plus_idPorts_expand X (routeTyping X) (concExtra X) (concreteCat X) r₀.program [] (by simp)
    rw [← hws] at hC hP
    have hr := plusCrossCupReads_of_disc_rd X hws h hv hfront hd hpair hc hmem hone hlink hk
      hY hold frZ (hfr k) hdom hed hχ hP hC hD
    have hK := plusCross_cupE_kindDrops X t hws hc (k := k) hsub hk (Expr.id []) (bandCupE (𝐫𝐜) (x :: xs))
      chiE ed h₁ hC hD
    have hA := rot_cupLayerReads_of_drop hK (ℓ := (lab z).2.1.2.2) (by
      intro a ha
      obtain ⟨b, hb, hab⟩ := mem_readLettersOf_bandCupE (𝐫𝐜) (x :: xs) a ha
      rw [readLettersOf_plusRC] at hab
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hab
      rcases hab with rfl | rfl
      · exact plus_colF_old X (hY b hb).1 (hold b hb)
      · exact plus_colF_old X (hY b hb).2 (hold b hb)) hr
    have hrc : ∀ a, readSlots ((𝐫𝐜) a) = [10, 13] := fun a => (readSlots_readCup_lc _ _ [a]).trans rfl
    have hread := bandCupsReads_of_cupLayerReads (𝐫𝐜) (fun a => congrArg List.length (hrc a)) _ _ _ hA
    intro i a hi
    have hlen := (List.getElem?_eq_some_iff.mp hi).1
    have hvals := rot_bandCupLetterVals (𝐫𝐜) hrc _ _ _ hread i hlen
    have hget : (x :: xs).getD i x = a := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget] at hvals
    have hmir := bandCupLetterVals_labelsMap (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
      (𝐫𝐜) (x :: xs) (lab z).2.1.2.2 ν hcups i
    erw [hmir]
    exact hvals


end SymPlGH.Paper.Section14Record
