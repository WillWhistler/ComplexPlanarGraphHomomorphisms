module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleKit
public import SymPlGH.Paper.Section14RecordZstarGateSound

/-!
# Chains reaching every carrier of a turn coordinate (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

A turn coordinate may be listed at several letters, and only the letters of leaves reading slots carry it
(`CarrierAt`). When every turn coordinate `m` has a chain at its value to a letter carrying it, from which every
carrier of `m` is reached by a chain moving nothing (a share step between a far letter and its dual), the turn tuple
at the values is the flow of a family of chains with share steps whose chain for `m` reaches every carrier of `m` with
the same move (`chainsCarriers_of_coordsS`, `eq_flowTurnsS_carriers`). At the private expression of the kit the
public coordinates and the coordinates carried by island letters give such a family (`privRoot_hO_carriers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section GenericCarriers

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {sm : Fin R₀.letters → Bool}

/-- **Chains at every turn coordinate reaching all its carriers give a family at the values reaching all carriers**
(Lemma 14.47): as `chains_of_coordsS`, when from the letter `x` of the chain of `m` every carrier of `m` is
reached by a chain moving nothing, the chain of `m` in the family reaches every carrier of `m` from a reader of its
start variable with the same move. -/
theorem chainsCarriers_of_coordsS (hr : ∀ a, RT.readerCount a ≤ d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none) (ρ : H)
    (c : CExpr R₀.signature) (hwc : wc.length = nTurns X ws letterCup c) (y : List (Fin d))
    (hcoord : ∀ m < wc.length, ∃ (x₀ x : ℕ × ℕ) (s : List (Option FlowStep × Bool)) (xs a a' : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters c 0 0 ∧ LetterChainS sm X ws letterCup passes tabTurns c
          x₀ s x ∧
        (x, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
        (y[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransportS T code act inProgram outP X ws ρ c y s) (V m) a a' ∧
        ∀ x', (x', m) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x' →
          ∃ s', LetterChainS sm X ws letterCup passes tabTurns c x s' x' ∧
            chainTransportS T code act inProgram outP X ws ρ c y s' = 1) :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool), ChainsOKS sm X ws letterCup passes tabTurns c Ch ∧
      TurnValuesAt (fun _ => True) kind wc ps sv V lit y (flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y) ∧
      ∀ x k, k < wc.length → (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x →
        ∃ x₀ s, (x₀, (Ch k).1) ∈ varLetters c 0 0 ∧ LetterChainS sm X ws letterCup passes tabTurns c x₀ s x ∧
          chainTransportS T code act inProgram outP X ws ρ c y s = chainTransportS T code act inProgram outP X ws ρ c y (Ch k).2 := by
  choose x₀ x s xs a a' is hv hl ht hk hy hsa hf hcar using hcoord
  let Ch : ℕ → ℕ × List (Option FlowStep × Bool) := fun m => if h : m < wc.length then (sv m, s m h) else (0, [])
  refine ⟨Ch, fun k hk => ?_, turnValuesAt_flowTurnsS hr hlit ρ c hwc Ch y fun m hm => ?_, fun z k hk hz hzc => ?_⟩
  · have hk' : k < wc.length := by omega
    refine ⟨x₀ k hk', x k hk', ?_, ?_, ht k hk'⟩
    · simp only [Ch, hk', ↓reduceDIte]
      exact hv k hk'
    · simp only [Ch, hk', ↓reduceDIte]
      exact hl k hk'
  · refine ⟨xs m hm, a m hm, a' m hm, is m hm, hk m hm, hy m hm, by simp [Ch, hm], hsa m hm, ?_⟩
    simp only [Ch, hm, ↓reduceDIte]
    exact hf m hm
  · obtain ⟨s', hs', h1⟩ := hcar k hk z hz hzc
    refine ⟨x₀ k hk, s k hk ++ s', ?_, letterChainS_append sm X ws letterCup passes tabTurns c _ _ _ _ _ (hl k hk) hs',
      ?_⟩
    · simp only [Ch, hk, ↓reduceDIte]
      exact hv k hk
    · simp only [Ch, hk, ↓reduceDIte, chainTransportS_append, h1, one_mul]

/-- **The turn tuple at the values is the flow of chains reaching every carrier of their coordinates** (Lemma
14.47): `eq_flowTurnsS_of_coords` with the carriers of `chainsCarriers_of_coordsS`. -/
theorem eq_flowTurnsS_carriers (hr : ∀ a, RT.readerCount a ≤ d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none) (ρ : H)
    (c : CExpr R₀.signature) (hwc : wc.length = nTurns X ws letterCup c) (y t : List (Fin d)) {refOK : ℕ → Prop}
    (href : ∀ m, refOK m) (ht : TurnValuesAt refOK kind wc ps sv V lit y t)
    (hcoord : ∀ m < wc.length, ∃ (x₀ x : ℕ × ℕ) (s : List (Option FlowStep × Bool)) (xs a a' : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters c 0 0 ∧ LetterChainS sm X ws letterCup passes tabTurns c
          x₀ s x ∧
        (x, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
        (y[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransportS T code act inProgram outP X ws ρ c y s) (V m) a a' ∧
        ∀ x', (x', m) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x' →
          ∃ s', LetterChainS sm X ws letterCup passes tabTurns c x s' x' ∧
            chainTransportS T code act inProgram outP X ws ρ c y s' = 1) :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool), ChainsOKS sm X ws letterCup passes tabTurns c Ch ∧
      t = flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y ∧
      ∀ x k, k < wc.length → (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x →
        ∃ x₀ s, (x₀, (Ch k).1) ∈ varLetters c 0 0 ∧ LetterChainS sm X ws letterCup passes tabTurns c x₀ s x ∧
          chainTransportS T code act inProgram outP X ws ρ c y s = chainTransportS T code act inProgram outP X ws ρ c y (Ch k).2 := by
  obtain ⟨Ch, hCh, hflow, hcar⟩ := chainsCarriers_of_coordsS hr passes tabTurns hlit ρ c hwc y hcoord
  refine ⟨Ch, hCh, eq_of_turnValuesAt ?_ hflow, hcar⟩
  exact ⟨ht.1, fun m hm => by
    obtain ⟨u, x, i, h1, h2, h3, h4⟩ := ht.2 m hm
    exact ⟨u, x, i, h1, h2, h3, fun hl _ => h4 hl (href m)⟩⟩

end GenericCarriers

section IslCarriers

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  {code : RT.Perms ↪ Fin d} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {sm : Fin R₀.letters → Bool}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  (slL dlL : ℕ → Bool)

/-- **The coordinate data of `flowTurnsS_of_islCoords_carriers`**: a coordinate with a chain at its value to a letter
from which every carrier of the coordinate is reached by a chain moving nothing (public), or a coordinate carried by an
island letter whose walk returns its start and a chain of its value, every carrier of the coordinate being reached from
the island letter by a chain moving nothing. -/
def IslCoordCarriers [RT.PrincipalReaders] (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (c : CExpr R₀.signature)
    (kind : ℕ → LabShape RT.letters) (ps : List ℕ) (sv : ℕ → ℕ) (V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s)))
    (y : List (Fin d)) (m : ℕ) : Prop :=
  (∃ (x₀ x : ℕ × ℕ) (s : List (Option FlowStep × Bool)) (xs a a' : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters c 0 0 ∧
        LetterChainS sm X ws letterCup passes tabTurns c x₀ s x ∧
        (x, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
        (y[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s) (V m) a a' ∧
        ∀ x', (x', m) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x' →
          ∃ s', LetterChainS sm X ws letterCup passes tabTurns c x s' x' ∧
            chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s' = 1) ∨
    ∃ (o : ℕ) (J : CExpr R₀.signature) (k : ℕ) (s : List (Option FlowStep × Bool)) (xs : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (o, J) ∈ leavesFrom c 0 ∧
      (∀ l s' t, J = .table l s' t → slL l = false → dlL l = true →
        k < (portWordAt ws t).length ∧ passes l s' t k) ∧
      islWalk ws slL dlL c o J k = some (sv m, s) ∧
      V m = listHom hτ.act hτ.mul (chainStepsVal T hτ code X ws c y s) ∧
      (islLetter ws o J k, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧
      kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧
      (∀ x₀ a, (x₀, sv m) ∈ varLetters c 0 0 → LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a →
        RT.letterSort a = RT.letterSort xs) ∧
      ∀ x', (x', m) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x' →
        ∃ s', LetterChainS sm X ws letterCup passes tabTurns c (islLetter ws o J k) s' x' ∧
          chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s' = 1

open Classical in
/-- **The turn tuple at the values is the flow of chains reaching every carrier when every coordinate is public or
carried by an island letter** (Lemmas 14.46 and 14.47): as `flowTurnsS_of_islCoords`,
every carrier of a coordinate being reached from the letter of its chain (public) or from its island letter by a chain
moving nothing (`IslCoordCarriers`). -/
theorem flowTurnsS_of_islCoords_carriers [RT.PrincipalReaders] (hr : ∀ a, RT.readerCount a ≤ d)
    (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      passes l s t j → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    (hshare : ∀ x x', ShareJoins sm X ws letterCup tabTurns c x x' → ∀ a,
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a →
        ∃ a', LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x' a' ∧ RT.letterSort a' = RT.letterSort a)
    {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ} {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none)
    (hwc : wc.length = nTurns X ws letterCup c) (y t : List (Fin d)) {refOK : ℕ → Prop}
    (href : ∀ m, refOK m) (ht : TurnValuesAt refOK kind wc ps sv V lit y t)
    (hcoord : ∀ m < wc.length, IslCoordCarriers (T := T) (code := code) (X := X) (ws := ws) (sm := sm)
      (letterCup := letterCup) (tabTurns := tabTurns) hτ slL dlL passes c kind ps sv V y m)
    (hvar : ∀ x i, (x, i) ∈ varLetters c 0 0 → TgtUnsummed sm X ws c 0 x) :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool), ChainsOKS sm X ws letterCup passes tabTurns c Ch ∧
      StartsUnsummedS sm X ws letterCup c Ch ∧
      t = flowTurnsS T code act (inPC T X ws) (outPC T X ws) X ws letterCup 1 c Ch y ∧
      ∀ x k, k < wc.length → (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x →
        ∃ x₀ s, (x₀, (Ch k).1) ∈ varLetters c 0 0 ∧ LetterChainS sm X ws letterCup passes tabTurns c x₀ s x ∧
          chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s =
            chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y (Ch k).2 := by
  have hpd : (fun l s t j => decide (passes l s t j) = true) = passes := by
    funext l s t j
    simp
  obtain ⟨Ch, hCh, hflow, hcar⟩ := eq_flowTurnsS_carriers (T := T) (code := code) (act := act)
    (inProgram := inPC T X ws) (outP := outPC T X ws) (sm := sm) hr passes tabTurns hlit 1 c hwc y t href ht
    (fun m hm => by
      rcases hcoord m hm with hp | ⟨o, J, k, s, xs, is, hJ, hk, hw, hV, hturn, hkind, hy, hsort, hcr⟩
      · exact hp
      · obtain ⟨x₀, s', a, a', hv, hch, ha, hf⟩ := islWalk_follows T hτ code X ws sm letterCup
          (fun l s t j => decide (passes l s t j)) tabTurns slL dlL c htyp hσ hdualL hds
          (fun o l s t j hJ hj hp => hcross o l s t j hJ hj (of_decide_eq_true hp)) hshare y hJ
          (fun l s' t hJ' h1 h2 => ⟨(hk l s' t hJ' h1 h2).1, decide_eq_true (hk l s' t hJ' h1 h2).2⟩) hw
        rw [hpd] at hch
        exact ⟨x₀, islLetter ws o J k, s', xs, a, a', is, hv, hch, hturn, hkind, hy, hsort x₀ a hv ha,
          by rw [hV]; exact hf, hcr⟩)
  exact ⟨Ch, hCh, fun k _ x hx => hvar x _ hx, hflow, hcar⟩

end IslCarriers

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐑" => routeTyping X


variable (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)

variable {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
  (ws : WordProgram)


set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws

open Classical in
/-- **The turn tuple at the values is the flow of chains reaching every carrier at the private expression of the kit**
(Lemmas 14.46 and 14.47; the hypothesis `hO` of the root data, with the chains of the
carriers `hCh` of the gate): `flowTurnsS_of_islCoords_carriers` at the kit, as `privRoot_hO`. -/
theorem privRoot_hO_carriers [(plusTDatum X 𝐑 𝐱).PrincipalReaders] {A : Equiv.Perm 𝐕 → Matrix (plusTDatum X 𝐑 𝐱).Reg
      (plusTDatum X 𝐑 𝐱).Reg (routeLetters X).K.K} {act : Equiv.Perm 𝐕 → (plusTDatum X 𝐑 𝐱).Perms →
      (plusTDatum X 𝐑 𝐱).Perms}
    {τ : Equiv.Perm 𝐕 → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    (hτ : SlotTwist (𝐓𝐋𝐔) A act (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) τ)
    (hrT : ∀ a, (plusTDatum X 𝐑 𝐱).readerCount a ≤ d) (c : CExpr (plusRD X 𝐑 𝐱).signature)
    (htyp : LetTyped (𝐗) ws c)
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      (𝐏𝐒) l s t j → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    (hshare : ∀ x x', ShareJoins (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐓𝐓) c x x' → ∀ a,
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c 0 x a →
        ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c 0 x' a' ∧
          (plusTDatum X 𝐑 𝐱).letterSort a' = (plusTDatum X 𝐑 𝐱).letterSort a)
    {kind : ℕ → LabShape (plusTDatum X 𝐑 𝐱).letters} {wc ps : List ℕ} {sv : ℕ → ℕ}
    {Vl : ℕ → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    {lit : ℕ → Option (Σ a : Fin (plusTDatum X 𝐑 𝐱).letters, Fin ((plusTDatum X 𝐑 𝐱).readerCount a))}
    (hlit : ∀ m, lit m = none) (hwc : wc.length = nTurns (𝐗) ws (𝐜𝐮) c) (y t : List (Fin d)) {refOK : ℕ → Prop}
    (href : ∀ m, refOK m) (ht : TurnValuesAt refOK kind wc ps sv Vl lit y t)
    (hcoord : ∀ m < wc.length, IslCoordCarriers (T := 𝐓𝐋𝐔) (code := code) (X := 𝐗) (ws := ws)
      (sm := plusSm X 𝐑 𝐱) (letterCup := 𝐜𝐮) (tabTurns := 𝐓𝐓) hτ (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐏𝐒) c kind ps
      sv Vl y m)
    (hread : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → plusSm X 𝐑 𝐱 a = false)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, plusSm X 𝐑 𝐱 a = false) :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool),
      ChainsOKS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) c Ch ∧ StartsUnsummedS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) c Ch ∧
      t = flowTurnsS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (𝐜𝐮) 1 c Ch y ∧
      ∀ x k, k < wc.length → (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) c 0 0 → CarrierAt (𝐗) ws (𝐜𝐮) c x →
        ∃ x₀ s, (x₀, (Ch k).1) ∈ varLetters c 0 0 ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) c x₀ s x ∧
          chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c y s =
            chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c y (Ch k).2 :=
  flowTurnsS_of_islCoords_carriers hτ (coreStripL (𝐤)) (coreLeafL (𝐤)) hrT (𝐏𝐒) c htyp
    (fun x => plusLifts_mate X 𝐑 𝐱 x) (fun l x => plusLifts_dual X 𝐑 𝐱 l x) (plusTDatum_sort_dual X 𝐑 𝐱) hcross
    hshare hlit hwc y t href ht hcoord (tgtUnsummed_of_varLetters c hread hsel)

end Kit

end SymPlGH.Paper.Section14Record
