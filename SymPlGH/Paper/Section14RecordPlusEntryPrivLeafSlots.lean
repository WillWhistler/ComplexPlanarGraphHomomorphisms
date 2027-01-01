module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLeafShape
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSitesLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsRegions

/-!
# The turn slots of a leaf of an island core name the variables of its decoder (Section 14.10, Lemma 14.47;
proof of Lemma 14.23)

At a turn tuple at the values of the group words (`TurnValuesAt`), a reference slot whose value is `1` carries the slot
that the text tuple names at its start variable (`slotVal_of_turnValuesAt_one`). At the leaf of a decoder leaf of an
island core the walk of the letter `k` of the target (`islWalk`) returns the variable of the reader of the output `k`
of the decoder, with the chain of the leaf (`islWalk_decoderLeafC`), and the value of that chain is `1`
(`chainStepsVal_leafChain`, at the composites of the decoder leaf found by `compInfo_posAt`). So a turn slot of the
leaf at the value of the chain of its letter `k` carries the slot of the variable of the decoder output `k`
(`leafSlot_eq`): the four equations of every letter of a leaf hold at the oracle, and the leaf slots need no test.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## A reference slot of value `1` -/

section Values

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {d : ℕ}

/-- **A reference slot at the value `1` carries the slot of its start variable**: at a turn tuple at the values of
the group words, a coordinate without explicit slot, read by its start, whose value is `1` has the label that the
text tuple names at its start variable. -/
theorem slotVal_of_turnValuesAt_one {refOK : ℕ → Prop} {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} {y t : List (Fin d)}
    (ht : TurnValuesAt refOK kind wc ps sv V lit y t) {m : ℕ} (hm : m < wc.length) (hlit : lit m = none)
    (href : refOK m) (hV : V m = 1) : slotVal t m = slotVal y (sv m) := by
  obtain ⟨u, x, i, hu, hui, -, hst⟩ := ht.2 m hm
  obtain ⟨xs, is, -, hy, heq⟩ := hst hlit href
  rw [hV] at heq
  have h2 := congrArg (fun p : Σ s, Fin (RT.slots s) => (p.2 : ℕ)) heq
  simp only [Equiv.Perm.coe_one, id, RecordDatum.readerSlot_val] at h2
  have hyv : slotVal y (sv m) = is.val := by simp [slotVal, hy]
  rw [hyv, slotVal, hu]
  simp [hui, h2]

end Values

/-! ## The composites at a position -/

section Comps

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] (outP : CExpr R₀.signature → H)

theorem length_compInfo_nComp : ∀ (ρ : H) (c : CExpr R₀.signature) (vb o : ℕ),
    (compInfo (outP := outP) ρ c vb o).length = nComp c
  | ρ, .comp f g, vb, o => by
      simp [compInfo, nComp, length_compInfo_nComp ρ f, length_compInfo_nComp ρ g]; omega
  | ρ, .tensor f g, vb, o => by simp [compInfo, nComp, length_compInfo_nComp _ f, length_compInfo_nComp ρ g]
  | _, .occ _, _, _ | _, .read _, _, _ | _, .select _, _, _ | _, .table _ _ _, _, _ | _, .identity _, _, _
  | _, .cup _, _, _ | _, .cap _, _, _ => rfl

/-- **The composites of a subterm at a position are composites of the expression**, the `j`-th of the subterm at
its right lift being the composite `i + j` of the expression read at the right lift `ρ`. -/
theorem compInfo_posAt {c d : CExpr R₀.signature} {o i vb : ℕ} (h : PosAt c d o i vb) (ρ : H) :
    ∃ ρd : H, ∀ (j : ℕ) (e : H × CExpr R₀.signature × CExpr R₀.signature × ℕ × ℕ),
      (compInfo (outP := outP) ρd d vb o)[j]? = some e → (compInfo (outP := outP) ρ c 0 0)[i + j]? = some e := by
  induction h with
  | refl => exact ⟨ρ, fun j e he => by simpa using he⟩
  | @compL f g o i vb _ ih =>
      obtain ⟨ρd, hd⟩ := ih
      refine ⟨ρd, fun j e he => ?_⟩
      have := hd (j + 1) e (by
        simp only [compInfo, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]
        exact he)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
  | @compR f g o i vb _ ih =>
      obtain ⟨ρd, hd⟩ := ih
      refine ⟨ρd, fun j e he => ?_⟩
      have hl := length_compInfo_nComp outP ρd f vb o
      have := hd (j + nComp f + 1) e (by
        simp only [compInfo, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by omega), show j + nComp f - (compInfo (outP := outP) ρd f vb o).length = j by
          omega]
        exact he)
      rwa [show i + (j + nComp f + 1) = i + 1 + nComp f + j by omega] at this
  | @tens_l f g o i vb _ ih =>
      obtain ⟨ρd, hd⟩ := ih
      refine ⟨permLift (outP g) ρd, fun j e he => ?_⟩
      exact hd j e (by
        simp only [compInfo]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]
        exact he)
  | @tens_r f g o i vb _ ih =>
      obtain ⟨ρd, hd⟩ := ih
      refine ⟨ρd, fun j e he => ?_⟩
      have hl := length_compInfo_nComp outP (permLift (outP g) ρd) f vb o
      have := hd (j + nComp f) e (by
        simp only [compInfo]
        rw [List.getElem?_append_right (by omega),
          show j + nComp f - (compInfo (outP := outP) (permLift (outP g) ρd) f vb o).length = j by omega]
        exact he)
      rwa [show i + (j + nComp f) = i + nComp f + j by omega] at this

/-- The second arm of the composite `i + j` of an expression, from that of the composite `j` of a subterm at the
position. -/
theorem compInfo_arm_posAt {c d : CExpr R₀.signature} {o i vb : ℕ} (h : PosAt c d o i vb) {j : ℕ}
    {g : CExpr R₀.signature} (hj : ∀ ρd : H, ((compInfo (outP := outP) ρd d vb o)[j]?).map (·.2.2.1) = some g) :
    ((compInfo (outP := outP) 1 c 0 0).getD (i + j) (1, c, c, 0, 0)).2.2.1 = g := by
  obtain ⟨ρd, hd⟩ := compInfo_posAt outP h 1
  have hj' := hj ρd
  obtain ⟨e, he, hge⟩ := Option.map_eq_some_iff.mp hj'
  rw [List.getD_eq_getElem?_getD, hd j e he]
  exact hge

end Comps

/-! ## The walk and the value of a letter of a decoder leaf -/

section Leaf

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (sm : Fin R₀.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (pass : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Bool) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (slL dlL : ℕ → Bool)

/-- **The walk of a letter of the leaf of a decoder leaf**: at a position of an expression, the walk of the letter
`k` of the target of the leaf, a leaf label, returns the variable of the reader of the output `k` of the decoder and
the chain of the leaf. -/
theorem islWalk_decoderLeafC {c : CExpr R₀.signature} {kd : Fin R₀.signature.coupons} {pV pw pe : ℕ × Bool}
    {pa l : ℕ} {p₁ p₀ : ℕ × Bool} {o₀ i₀ vb₀ : ℕ} (hpos : PosAt c (decoderLeafC kd pV pw pe pa l p₁ p₀) o₀ i₀ vb₀)
    (hsl : slL l = false) (hdl : dlL l = true)
    (hV : (portWordAt ws pV).length = 1) (he : (portWordAt ws pe).length = 0) {k : ℕ}
    (hk : k < (portWordAt ws pw).length) (hko : k < ((R₀.signature.output kd).dropLast).length)
    (hs : 1 + k < (portWordAt ws p₁).length) (hcont : tableCont ws p₁ (portWordAt ws p₁).length k = 1 + k) :
    islWalk ws slL dlL c (o₀ + 10) (.table l p₁ p₀) k =
      some (vb₀ + (R₀.signature.input kd).length + 1 + k,
        [(some (FlowStep.band (i₀ + 1) k), true), (some (FlowStep.band i₀ (1 + k)), true),
          (some (FlowStep.cross (o₀ + 10) k), true)]) := by
  simp only [islWalk, hsl, hdl, and_self, ↓reduceIte]
  exact islLeafChain_decoderLeafC ws hpos hV he hk hko hs hcont

/-- **The value of the chain of a letter of the leaf of a decoder leaf is `1`**, when the leaf has the source
`[Aᵛ] Z [A]` and the target `Z`, the empty port is empty, and the letters of the rail have permutation `1`. -/
theorem chainStepsVal_decoderLeafC (hactOne : ∀ t, act t 1 = 1) {c : CExpr R₀.signature} (y : List (Fin d))
    {kd : Fin R₀.signature.coupons} {pV pw pe : ℕ × Bool} {pa l : ℕ} {p₁ p₀ : ℕ × Bool} {o₀ i₀ vb₀ : ℕ}
    (hpos : PosAt c (decoderLeafC kd pV pw pe pa l p₁ p₀) o₀ i₀ vb₀) {k : ℕ} (hk : k < (portWordAt ws pw).length)
    (hpe : portWordAt ws pe = [])
    (hVl : ∀ a ∈ portWordAt ws pV, T.σ (X.letterOf a) = 1)
    (hVd : ∀ a ∈ portWordAt ws pV, T.σ (X.letterOf (dualLetter a)) = 1)
    (aV a : Letter) (Z : Word) (hsrc : portWordAt ws p₁ = aV :: (Z ++ [a])) (htgt : portWordAt ws p₀ = Z)
    (hkZ : k ≤ Z.length) (htc : tableCont ws p₁ (portWordAt ws p₁).length k = k + 1)
    (haV : T.σ (X.letterOf aV) = 1) (ha : T.σ (X.letterOf a) = 1) :
    chainStepsVal T hτ code X ws c y [(some (FlowStep.band (i₀ + 1) k), true),
      (some (FlowStep.band i₀ (1 + k)), true), (some (FlowStep.cross (o₀ + 10) k), true)] = 1 := by
  set D := decoderLeafC kd pV pw pe pa l p₁ p₀ with hD
  have hi₂ : ((compInfo (outP := outPC T X ws) 1 c 0 0).getD (i₀ + 1) (1, c, c, 0, 0)).2.2.1 =
      .tensor (.identity pw) (.tensor (.cap pV) (.identity pe)) :=
    compInfo_arm_posAt (outPC T X ws) hpos fun ρd => by simp [hD, decoderLeafC, compInfo]
  have hi₁ : ((compInfo (outP := outPC T X ws) 1 c 0 0).getD (i₀ + 0) (1, c, c, 0, 0)).2.2.1 = .table l p₁ p₀ :=
    compInfo_arm_posAt (outPC T X ws) hpos fun ρd => by simp [hD, decoderLeafC, compInfo]
  rw [Nat.add_zero] at hi₁
  -- the leaf of the table
  have hmem : (o₀ + 10, (CExpr.table l p₁ p₀ : CExpr R₀.signature)) ∈ leavesFrom c 0 := by
    refine leavesFrom_posAt hpos _ ?_
    simp [hD, decoderLeafC, leavesFrom, leafCount, decoderExpr]
  rw [leavesFrom_eq_leafInfo (outP := outPC T X ws) 1 c 0] at hmem
  obtain ⟨e, he, hee⟩ := List.mem_map.mp hmem
  obtain ⟨eo, el, eρ⟩ := e
  simp only [Prod.mk.injEq] at hee
  obtain ⟨rfl, rfl⟩ := hee
  have hleaf := leafAtX_of_mem T X ws he
  exact chainStepsVal_leafChain T hτ code X ws hactOne c y (i₀ + 1) k i₀ (1 + k) (o₀ + 10) k pw pV pe hi₂ hk hpe hVl hVd
    l p₁ p₀ hi₁ l p₁ p₀ eρ hleaf aV a Z hsrc htgt hkZ htc haV ha

/-- **A turn slot of a leaf of a decoder leaf carries the slot of the variable of its decoder output** (Lemma
14.47): at a turn tuple at the values of the group words, a reference coordinate `m` read by its start, whose
start variable and value are those of the walk of the letter `k` of the target of the leaf (as the coordinates of the
island entries are, `flowTurnsS_of_islCoords`), carries the slot that the text tuple names at the variable of the
reader of the output `k` of the decoder: the value of the chain of the leaf is `1`. -/
theorem leafSlot_eq [RT.PrincipalReaders] (hactOne : ∀ t, act t 1 = 1) {c : CExpr R₀.signature} (y t : List (Fin d))
    {refOK : ℕ → Prop} {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ} {sv : ℕ → ℕ}
    {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))} {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))}
    (ht : TurnValuesAt refOK kind wc ps sv V lit y t) {m : ℕ} (hm : m < wc.length) (hlit : lit m = none)
    (href : refOK m)
    {kd : Fin R₀.signature.coupons} {pV pw pe : ℕ × Bool} {pa l : ℕ} {p₁ p₀ : ℕ × Bool} {o₀ i₀ vb₀ : ℕ}
    (hpos : PosAt c (decoderLeafC kd pV pw pe pa l p₁ p₀) o₀ i₀ vb₀) (hsl : slL l = false) (hdl : dlL l = true)
    {k : ℕ} {s : List (Option FlowStep × Bool)}
    (hwalk : islWalk ws slL dlL c (o₀ + 10) (.table l p₁ p₀) k = some (sv m, s))
    (hVm : V m = listHom hτ.act hτ.mul (chainStepsVal T hτ code X ws c y s))
    (hV1 : (portWordAt ws pV).length = 1) (hpe : portWordAt ws pe = [])
    (hk : k < (portWordAt ws pw).length) (hko : k < ((R₀.signature.output kd).dropLast).length)
    (hVl : ∀ a ∈ portWordAt ws pV, T.σ (X.letterOf a) = 1)
    (hVd : ∀ a ∈ portWordAt ws pV, T.σ (X.letterOf (dualLetter a)) = 1)
    (aV a : Letter) (Z : Word) (hsrc : portWordAt ws p₁ = aV :: (Z ++ [a])) (htgt : portWordAt ws p₀ = Z)
    (hkZ : k ≤ Z.length) (htc : tableCont ws p₁ (portWordAt ws p₁).length k = k + 1)
    (haV : T.σ (X.letterOf aV) = 1) (ha : T.σ (X.letterOf a) = 1) :
    sv m = vb₀ + (R₀.signature.input kd).length + 1 + k ∧
      slotVal t m = slotVal y (vb₀ + (R₀.signature.input kd).length + 1 + k) := by
  have hs1 : 1 + k < (portWordAt ws p₁).length := by
    rw [hsrc]
    simp only [List.length_cons, List.length_append, List.length_singleton]
    omega
  have hw := islWalk_decoderLeafC ws slL dlL hpos hsl hdl hV1
    (by rw [hpe]; rfl) hk hko hs1 (by rw [htc]; omega)
  rw [hwalk, Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨hsv, rfl⟩ := hw
  have hval := chainStepsVal_decoderLeafC T hτ code X ws hactOne y hpos hk hpe hVl hVd aV a Z hsrc htgt hkZ htc haV ha
  have hV1' : V m = 1 := by rw [hVm, hval, map_one]
  refine ⟨hsv, ?_⟩
  rw [← hsv]
  exact slotVal_of_turnValuesAt_one ht hm hlit href hV1'

end Leaf

end SymPlGH.Paper.Section14Record
