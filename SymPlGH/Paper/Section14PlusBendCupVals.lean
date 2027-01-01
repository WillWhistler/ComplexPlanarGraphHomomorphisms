module

public import SymPlGH.Paper.Section14PlusBendCupNames
public import SymPlGH.Paper.Section14PlusC3LegsOn
public import SymPlGH.Paper.Section14PlusPartialSim
public import SymPlGH.Paper.Section14PlusTextDiscLiftsE2
public import SymPlGH.Paper.Section14PlusC3FrontOn
public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeysOn
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapDiscDiag

/-!
# The values at the legs of a bend and at the caps that close them (Step 14.46, proof of Lemma 14.36)

The names of the runs at the front variables of a bend key are those at the readers of its cups, and the two legs of a
letter carry one name (`plusBend_frontNames_on`, `plusBend_legNames_on`). The readers at these coordinates read the
letters of the bend word (`plusBend_kinds_on`: the front variables from the readers of the front of the key, the cups
from the readers of the nested read cups), and a letter and its dual have the same readers. So the values of the labels
of the root at these coordinates agree: at the `i`-th front variable and the `i`-th reader of the cups
(`plusBend_frontVals_on`), and at the two legs of every letter (`plusBend_legVals_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊𝐂" => plusLoopCaps X (routeTyping X) (concExtra X)
local notation "𝐂" => concreteCat X
local notation "𝐏𝐃" => plusDataKit X (routeBlocks X) (routeBanks X)
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐖" => (concreteCat X).plusProgram r₀.program
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐚𝐜" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
/-- The turn coordinates of the closed text of the flattened term of `Δ`. -/
local notation "𝐰𝐜" => wordCoords ((concreteCat X).plusProgram r₀.program) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ((concreteCat X).plusProgram r₀.program))
  (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) (Record.program r₀))))

variable {r₀ : Record}

set_option maxHeartbeats 4000000 in
/-- **Values at two reader coordinates off the variables with the same name of the run agree**, for letters with the
same readers. -/
theorem plus_valsAt_eq_of_names_on {ws : WordProgram} {c : CExpr (𝐔).signature} {t : ClosedTextOn X ws c} (z : t.Tuple)
    {j j' : ℕ} (hj : j ∉ t.ps) (hj' : j' ∉ t.ps) {a a' : Fin (𝐔).letters}
    (hk : (Expr.kindIdx t.E).getD j 0 = a.succ) (hk' : (Expr.kindIdx t.E).getD j' 0 = a'.succ)
    (hrc : (𝐔).readerCount a = (𝐔).readerCount a') (hn : plusHidOn X r₀ t z j = plusHidOn X r₀ t z j') :
    valsAt t.E (plusRootLab ws t.hE (plusHidOn X r₀ t) z) j = valsAt t.E (plusRootLab ws t.hE (plusHidOn X r₀ t) z) j' := by
  have hs : ∀ {i : ℕ} {b : Fin (𝐔).letters}, (Expr.kindIdx t.E).getD i 0 = b.succ →
      (Expr.kindIdx t.E)[i]? = some b.succ := by
    intro i b hb
    rw [List.getD_eq_getElem?_getD] at hb
    cases hx : (Expr.kindIdx t.E)[i]? with
    | none => rw [hx] at hb; exact absurd hb.symm (Fin.succ_ne_zero _)
    | some y => rw [hx] at hb; exact congrArg some hb
  have hp1 := plusRootPres_of_reader_on X (plusHidOn X r₀ t) z (hE := t.hE)
    (fun ⟨i, hi⟩ => hj (hi ▸ List.get_mem _ _)) (kindAt_of_kindIdx (𝐓𝐋𝐔) (hs hk))
  have hp2 := plusRootPres_of_reader_on X (plusHidOn X r₀ t) z (hE := t.hE)
    (fun ⟨i, hi⟩ => hj' (hi ▸ List.get_mem _ _)) (kindAt_of_kindIdx (𝐓𝐋𝐔) (hs hk'))
  refine plus_valsAt_eq_of_pres_on X (plusHidOn X r₀ t) z hk hk' hrc ?_
  rw [hp1, hp2, hn]

set_option maxHeartbeats 16000000 in
/-- **The readers at the front variables and at the readers of the cups of a bend read the letters of the bend word**:
at the positions `ℓ` and `2m - 1 - ℓ` the letter `Xw[ℓ]` and its dual. -/
theorem plusBend_kinds_on {Δ : 𝔻} {t : ClosedTextOn X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀)))}
    {dimE : ℕ → ℕ} (h : PieceHyps (𝐂) r₀.program dimE) (leaf : 𝔻 → Bool) (hv : Δ.Valid (𝐊 r₀))
    (hfront : Δ.front (𝐊 r₀) = []) (hden : PartsDen (𝐂) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (𝐂) r₀.program Δ)
    {k : PlusDiscKey X} (hkl : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {Xw : Word} (hk : k.1 = .bend Xw)
    {d : PlusDiscAtDataOn X r₀ t} (hd : d.Valid (plusHidOn X r₀ t) k) {ℓ : ℕ} (hℓ : ℓ < Xw.length) :
    (Expr.kindIdx t.E).getD ((plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).getD ℓ 0) 0 = (𝐥𝐨 Xw[ℓ]).succ ∧
      (Expr.kindIdx t.E).getD (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD ℓ 0) 0 = (𝐥𝐨 Xw[ℓ]).succ ∧
      (Expr.kindIdx t.E).getD ((plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).getD (2 * Xw.length - 1 - ℓ) 0) 0 = (𝐥𝐨 (dualLetter Xw[ℓ])).succ ∧
      (Expr.kindIdx t.E).getD (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD (2 * Xw.length - 1 - ℓ) 0) 0 = (𝐥𝐨 (dualLetter Xw[ℓ])).succ := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only at hk hkl hd ⊢
  subst hk
  have hm := (mem_plusDiscList.mp hkl).1
  -- the front variables
  have hK := plusFrontVarsKindsOn_keys X r₀ t rfl h leaf hv hfront hden hp t.hE hkl
  simp only at hK
  have hlen : (((Disc.bend Xw).front (𝐊 r₀)).map (𝐗).letterOf).length = 2 * Xw.length := by
    simp [Disc.front, dualStr]; omega
  have f1 := plusFrontVarsKindsOn_kindIdx X r₀ t _ _ _ hK ℓ (by rw [hlen]; omega)
  have f2 := plusFrontVarsKindsOn_kindIdx X r₀ t _ _ _ hK (2 * Xw.length - 1 - ℓ) (by rw [hlen]; omega)
  have l1 : (((Disc.bend Xw).front (𝐊 r₀)).map (𝐗).letterOf)[ℓ]'(by rw [hlen]; omega) = 𝐥𝐨 Xw[ℓ] := by
    simp only [Disc.front, List.getElem_map]
    rw [List.getElem_append_left hℓ]
    rfl
  have l2 : (((Disc.bend Xw).front (𝐊 r₀)).map (𝐗).letterOf)[2 * Xw.length - 1 - ℓ]'(by rw [hlen]; omega) =
      𝐥𝐨 (dualLetter Xw[ℓ]) := by
    simp only [Disc.front, List.getElem_map]
    rw [List.getElem_append_right (by omega)]
    simp only [dualStr, List.getElem_reverse, List.getElem_map, List.length_map]
    have e : Xw.length - 1 - (2 * Xw.length - 1 - ℓ - Xw.length) = ℓ := by omega
    simp only [e]
    rfl
  rw [l1] at f1
  rw [l2] at f2
  -- the readers of the cups
  have hsub : (Δ.term (𝐊 r₀)).sub k2 = some ((Disc.bend Xw).term (𝐊 r₀)) :=
    (Section14Composite.Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_discPruned leaf Δ _ hm)).1
  have hdk := partsDen_at_sub hden hsub
  have hpl : (𝐂).Listed (Xw ++ WordNode.dualWord Xw) :=
    (hdk.1 ((𝐊 r₀).cup Xw) (by simp [Disc.term, Term.parts])).2.2
  have hlist : (𝐂).Listed Xw := fun a ha => hpl a (List.mem_append_left _ ha)
  have hexp : CExpr.expandVars (𝐗) (𝐖) ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Xw)) =
      some (⟨d.u, d.v, d.e⟩, d.ps) := hd.1
  have hne : Xw ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hcl : (cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).length = 2 * Xw.length :=
    (length_cupChainCoords _ _).trans ((length_bendWord _ _).trans (congrArg (2 * ·) (List.length_map _)))
  obtain ⟨w1, w2⟩ := plusCupPorts_wordCoords X r₀.program Xw hne hlist _ _ hexp ℓ hℓ
  obtain ⟨kd1, kd2⟩ := plusCupPorts_kinds X r₀.program Xw hne hlist _ _ hexp ℓ hℓ _ _ w1 w2
  have hb : ∀ {m j : ℕ}, (wordCoords (𝐖) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐖))
      ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Xw)))[m]? = some j → j < Expr.arity d.e :=
    fun hm => readSlots_lt _ _ (plusWordCoords_sub_readSlots X (routeTyping X) (concExtra X) (𝐖) _ hexp _
      (List.mem_of_getElem? hm))
  have hdisc := (DiscAt.kindIdx_getD hd.2).2
  have c1 := getD_map_add_coords (cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))) d.o (i := ℓ) (by omega)
  have c2 := getD_map_add_coords (cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))) d.o
    (i := 2 * Xw.length - 1 - ℓ) (by omega)
  refine ⟨f1, ?_, f2, ?_⟩
  · exact (congrArg (fun j => (Expr.kindIdx t.E).getD j 0) c1).trans ((hdisc _ (hb w1)).trans kd1)
  · exact (congrArg (fun j => (Expr.kindIdx t.E).getD j 0) c2).trans ((hdisc _ (hb w2)).trans kd2)

set_option maxHeartbeats 16000000 in
/-- **The values at the front variables of a bend are those at the readers of its cups** (Step 14.46; part (a) of the
value of a bend key in the fold of Lemma 14.36, in the form of values): at every position `i` of the bend word. -/
theorem plusBend_frontVals_on {Δ : 𝔻} {t : ClosedTextOn X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀)))}
    {dimE : ℕ → ℕ} (h : PieceHyps (𝐂) r₀.program dimE) (leaf : 𝔻 → Bool) (hv : Δ.Valid (𝐊 r₀))
    (hfront : Δ.front (𝐊 r₀) = []) (hden : PartsDen (𝐂) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (𝐂) r₀.program Δ)
    (hone : PlusOneStart X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    (hlink : PlusTurnsLinkedOn X r₀ (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    {k : PlusDiscKey X} (hkl : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {Xw : Word} (hk : k.1 = .bend Xw)
    (hold : ∀ a ∈ Xw, a.1 ∈ (𝐂).oldNames) {d : PlusDiscAtDataOn X r₀ t} (hd : d.Valid (plusHidOn X r₀ t) k)
    (z : t.Tuple) :
    ∀ i < 2 * Xw.length,
      valsAt t.E (plusRootLab (𝐖) t.hE (plusHidOn X r₀ t) z) ((plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).getD i 0) =
        valsAt t.E (plusRootLab (𝐖) t.hE (plusHidOn X r₀ t) z) (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD i 0) := by
  intro i hi
  obtain ⟨m1, m2⟩ := plusBend_coords_turns_on X h leaf hv hfront hden hp hone hlink (mem_plusDiscList.mp hkl).1 hk hold hd z i hi
  have hn := plusBend_frontNames_on X h leaf hv hfront hden hp hone hlink (mem_plusDiscList.mp hkl).1 hk hold hd z i hi
  by_cases hlt : i < Xw.length
  · obtain ⟨k1, k2, -, -⟩ := plusBend_kinds_on X h leaf hv hfront hden hp hkl hk hd hlt
    exact plus_valsAt_eq_of_names_on X z (wrapDisc_off_vars X (hE := t.hE) m1) (wrapDisc_off_vars X (hE := t.hE) m2)
      k1 k2 rfl hn
  · have e : 2 * Xw.length - 1 - (2 * Xw.length - 1 - i) = i := by omega
    obtain ⟨-, -, k1, k2⟩ := plusBend_kinds_on X h leaf hv hfront hden hp hkl hk hd
      (ℓ := 2 * Xw.length - 1 - i) (by omega)
    rw [e] at k1 k2
    exact plus_valsAt_eq_of_names_on X z (wrapDisc_off_vars X (hE := t.hE) m1) (wrapDisc_off_vars X (hE := t.hE) m2)
      k1 k2 rfl hn

set_option maxHeartbeats 16000000 in
/-- **The values at the two legs of every letter of a bend agree** (Step 14.46; part (b), in the form of values): at
the readers of the nested read cups at the positions `i` and `2m - 1 - i` of the bend word. -/
theorem plusBend_legVals_on {Δ : 𝔻} {t : ClosedTextOn X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀)))}
    {dimE : ℕ → ℕ} (h : PieceHyps (𝐂) r₀.program dimE) (leaf : 𝔻 → Bool) (hv : Δ.Valid (𝐊 r₀))
    (hfront : Δ.front (𝐊 r₀) = []) (hden : PartsDen (𝐂) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (𝐂) r₀.program Δ)
    (hone : PlusOneStart X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    (hlink : PlusTurnsLinkedOn X r₀ (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    {k : PlusDiscKey X} (hkl : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {Xw : Word} (hk : k.1 = .bend Xw)
    (hold : ∀ a ∈ Xw, a.1 ∈ (𝐂).oldNames) {d : PlusDiscAtDataOn X r₀ t} (hd : d.Valid (plusHidOn X r₀ t) k)
    (z : t.Tuple) :
    ∀ i < Xw.length,
      valsAt t.E (plusRootLab (𝐖) t.hE (plusHidOn X r₀ t) z) (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD i 0) =
        valsAt t.E (plusRootLab (𝐖) t.hE (plusHidOn X r₀ t) z) (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD (2 * Xw.length - 1 - i) 0) := by
  intro i hi
  obtain ⟨-, m1⟩ := plusBend_coords_turns_on X h leaf hv hfront hden hp hone hlink (mem_plusDiscList.mp hkl).1 hk hold hd z i (by omega)
  obtain ⟨-, m2⟩ := plusBend_coords_turns_on X h leaf hv hfront hden hp hone hlink (mem_plusDiscList.mp hkl).1 hk hold hd z (2 * Xw.length - 1 - i) (by omega)
  obtain ⟨-, k1, -, k2⟩ := plusBend_kinds_on X h leaf hv hfront hden hp hkl hk hd hi
  exact plus_valsAt_eq_of_names_on X z (wrapDisc_off_vars X (hE := t.hE) m1) (wrapDisc_off_vars X (hE := t.hE) m2)
    k1 k2 (plusC3_readerCount_dual X _) (plusBend_legNames_on X h leaf hv hfront hden hp hone hlink (mem_plusDiscList.mp hkl).1 hk hold hd z i hi)

end SymPlGH.Paper.Section14Record
