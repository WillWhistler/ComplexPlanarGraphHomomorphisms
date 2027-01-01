module

public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowOracle
public import SymPlGH.Even.Direct.TurnValues
public import SymPlGH.Even.Direct.Lifted.LiftedElimTensor
public import SymPlGH.Even.Direct.CupCapFollowsKeys

/-!
# The turn tuple of the oracle of `D⁺` at the values of the decorations (Section 14.10, Lemma 14.47;
Lemma 14.37)

The oracle of the walk on `D⁺` (`plusOracleR`) is read at the typed decorated program with the values of the
decorations and the members of its oracle table. When these values are the values in `G ⋊ H` of the leaves of a list
of group words (`pairValue`), the members after the decorations (the member named `k` is the value at `k + M`), the
turn tuple read from the oracle is at the values of the products of the members and the decorations of its slots
(`turnValuesAt_plusOracleR`, from `turnValuesAt_typed`): the slot at every turn coordinate is the image of the start
of its label under the product of the member and the decorations of its path (Lemma 14.47, the name of the
letter `p` at the occurrence `o` is `a_o (ν_Y (p))`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

/-! ## Renaming the members of an oracle table -/

section Rename

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}

theorem decoSel_map_map {G G' G'' : Type} (f : G' → G'') (g : G → G') :
    ∀ σ : DecoSel R₀ G, (σ.map g).map f = σ.map (f ∘ g)
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by simp only [DecoSel.map, decoSel_map_map f g x, decoSel_map_map f g y]
  | .dupRef _ _ _ _ => rfl

/-- **The members of an oracle table renamed by a map.** -/
def renameMembers (f : ℕ → ℕ) (turns : List (ℕ × DecoSel R₀ ℕ)) : List (ℕ × DecoSel R₀ ℕ) :=
  turns.map fun t => (t.1, t.2.map f)

/-- **The untyped oracle of a table read through renamed members** is the oracle of the renamed table. -/
theorem tableOracle_renameMembers {RT : RecordDatum L} (turns : List (ℕ × DecoSel R₀ ℕ)) (f : ℕ → ℕ) (val : ℕ → RT.Perms) :
    tableOracle turns (val ∘ f) = tableOracle (renameMembers f turns) val := by
  funext off
  unfold tableOracle renameMembers
  rw [lookup_mapTable, decoSel_map_map]

end Rename

/-! ## The oracle of `D⁺` at the values of the decorations -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

variable {RT : RecordDatum (routeLetters X).K} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT (plusRD X R ex).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (plusRD X R ex).readerCount a) (ws : WordProgram)
  (Pd : DecoProgram) (turns : List (ℕ × DecoSel (plusRD X R ex) ℕ)) (c : CExpr (plusRD X R ex).signature)

local notation "𝒳" => plusX X R ex


/-- **The lifts of the turn coordinates of the word nodes of an expression of `D⁺`**, read at the right lift `1`. -/
def plusSlotLifts : List (List G) :=
  slotLiftsC TL 𝒳 ws (turnCoords 𝒳 (letterCupOf (R := plusRD X R ex) (plusLo X R ex)
    ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)))
    ws) (EvenProg.outPC TL 𝒳 ws) 1 c

/-- **The oracle of `D⁺` reads the turn tuple of the typed oracle at the lifts of the turn coordinates.** -/
theorem oracleTurns_plusOracleR {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (PT : DecoProgram) (DT : DecoReading RT)
    (val : ℕ → RT.Perms) :
    oracleTurns hr (decoAlg PT DT) (plusOracleR X R ex TL hreaders₀ ws Pd turns val c) c 0 =
      oracleTurns hr (decoAlg PT DT) (tdOracleL TL (𝒳).letterOf hreaders₀ Pd (tableOracle turns val)
        (plusSlotLifts X R ex TL ws c)) c 0 :=
  oracleTurns_congr c 0 fun k _ hk =>
    routeOracleExt_of_lt _ _ _ _ _ TL hreaders₀ ws Pd turns val _ c (by omega)

variable {loT : Letter → Fin RT.letters} {A : G → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
  {act : G → RT.Perms → RT.Perms} {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist TL A act (plusRD X R ex).readerCount hreaders₀ τ) (st : ℕ × ℕ → G × Fin (plusRD X R ex).letters)

/-- **The turn tuple of the oracle of `D⁺` is at the values of the products of the members and the decorations of its
slots** (Lemma 14.47): at the values in `G ⋊ H` of the leaves of the group words `base` for the decorations
(the decoration `h` at the value `h`) and for the members (the member `k` at the value `k + M`), when the twists type
the references of the renamed table at the lifts of the turn coordinates and the twists `κ` type the nodes they twist,
the slot at every turn coordinate read from the oracle is the image of the global slot of the start of its label
under the value of the product of its member and its decorations. -/
theorem turnValuesAt_plusOracleR [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
    (hpos : ∀ a, 0 < (plusRD X R ex).readerCount a) {tl : Letter → G → Letter}
    (hlo : ∀ x l, loT (tl x l) = TL.lo l ((𝒳).letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝒳).letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading (plusRD X R ex))
    (untyped : Fin RT.letters → Fin (plusRD X R ex).letters)
    (hcount : ∀ a, (plusRD X R ex).readerCount (untyped a) = RT.readerCount a)
    (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × G) (M : ℕ) (κ : ℕ → G)
    (hκ : ∀ i u, TypesNode TL (𝒳).letterOf st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) Pd i u →
      TypesNode TL (𝒳).letterOf st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) Pd i (κ i))
    (htyped : TypedRefsL TL (𝒳).letterOf st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) Pd
      (renameMembers (· + M) turns) (plusSlotLifts X R ex TL ws c) c)
    (kind : ℕ → LabShape RT.letters) (wc ps : List ℕ) (sv : ℕ → ℕ) (y : List (Fin d))
    (hlen : (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns) (plusSlotLifts X R ex TL ws c) Pd c
      0).length = wc.length) (refOff : ℕ × DecoLetter → Bool)
    (hstart : ∀ m dl, (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (plusSlotLifts X R ex TL ws c) Pd c 0)[m]? = some (.inl dl) → refOff dl = true →
      kind (ps.getD (sv m) 0) = .reader (TL.lo (st dl.2.2.1).1 (st dl.2.2.1).2) ∧
        (y[sv m]?).map Fin.val = some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val) :
    TurnValuesAt (TurnRefOK refOff (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (plusSlotLifts X R ex TL ws c) Pd c 0)) kind wc ps sv
      (turnValue G τ base Pd (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (plusSlotLifts X R ex TL ws c) Pd c 0) leaf)
      (turnLit (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns) (plusSlotLifts X R ex TL ws c) Pd
        c 0)) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL (𝒳).letterOf tl Pd)
          (tdReading D₀ loT untyped hcount (fun h => (pairValue hτ.act hτ.mul base leaf h).left) Pd act κ))
        (plusOracleR X R ex TL hreaders₀ ws Pd turns (fun k => (pairValue hτ.act hτ.mul base leaf (k + M)).left) c)
        c 0) := by
  have e := oracleTurns_plusOracleR X R ex TL hreaders₀ ws Pd turns c hr
    (typedDecoProgram TL (𝒳).letterOf tl Pd)
    (tdReading D₀ loT untyped hcount (fun h => (pairValue hτ.act hτ.mul base leaf h).left) Pd act κ)
    (fun k => (pairValue hτ.act hτ.mul base leaf (k + M)).left)
  rw [e]
  have hval : (fun k => (pairValue hτ.act hτ.mul base leaf (k + M)).left) =
      (fun m => (pairValue hτ.act hτ.mul base leaf m).left) ∘ (· + M) := rfl
  rw [hval, tableOracle_renameMembers]
  exact turnValuesAt_typed hτ st hr hpos hreaders₀ hlo hdual hsd D₀ untyped hcount Pd base hbase leaf κ hκ
    (renameMembers (· + M) turns) (plusSlotLifts X R ex TL ws c) c htyped kind wc ps sv y hlen refOff hstart

/-! ## The oracle table of `D⁺` has no explicit slot -/

section NoLit

variable {L' : PlanarCounting.Statement.ExactFieldPresentation} {S₀ : RecordDatum L'}

/-- **A term without explicit letters**: every explicit word in it is empty. -/
def NoLitSel {G' : Type} : DecoSel S₀ G' → Prop
  | .lit s => s = []
  | .ref _ _ _ => True
  | .cat x y => NoLitSel x ∧ NoLitSel y
  | .dupRef _ _ _ _ => True

theorem noLitSel_map {G' G'' : Type} (f : G' → G'') : ∀ σ : DecoSel S₀ G', NoLitSel σ → NoLitSel (σ.map f)
  | .lit _, h => h
  | .ref _ _ _, _ => trivial
  | .cat x y, h => ⟨noLitSel_map f x h.1, noLitSel_map f y h.2⟩
  | .dupRef _ _ _ _, _ => trivial

theorem noLitSel_catAll {G' : Type} : ∀ xs : List (DecoSel S₀ G'), (∀ x ∈ xs, NoLitSel x) →
    NoLitSel (DecoSel.catAll xs)
  | [], _ => rfl
  | x :: xs, h => ⟨h x List.mem_cons_self, noLitSel_catAll xs fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- **The values of the oracle table with read caps have no explicit letter.** -/
theorem noLitSel_wordTurnAt (ws' : WordProgram) (trL base off : ℕ) (J : CExpr S₀.signature) :
    NoLitSel (wordTurnAt (R₀ := S₀) ws' trL base off J) := by
  cases J with
  | cup q =>
      refine noLitSel_catAll _ fun x hx => ?_
      simp only [List.mem_append, List.mem_map, List.mem_reverse] at hx
      rcases hx with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;> trivial
  | cap q =>
      refine noLitSel_catAll _ fun x hx => ?_
      simp only [List.mem_append, List.mem_map, List.mem_reverse] at hx
      rcases hx with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;> trivial
  | table l s t =>
      simp only [wordTurnAt]
      split_ifs
      · trivial
      · rfl
  | _ => rfl

theorem exists_mem_of_lookup {α : Type} : ∀ (l : List (ℕ × α)) {k : ℕ} {a : α}, l.lookup k = some a →
    ∃ p ∈ l, p.2 = a
  | [], _, _, h => by cases h
  | p :: l, k, a, h => by
      by_cases hk : k = p.1
      · refine ⟨p, List.mem_cons_self, ?_⟩
        simp only [List.lookup, hk, beq_self_eq_true] at h
        exact Option.some.inj h
      · have h1 : (k == p.1) = false := beq_false_of_ne hk
        simp only [List.lookup, h1] at h
        obtain ⟨q, hq, e⟩ := exists_mem_of_lookup l h
        exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

/-- **Every value of the oracle table of an expression with read caps, its members renamed, has no explicit
letter.** -/
theorem noLitSel_lookup_renameMembers (ws' : WordProgram) (trL base : ℕ) (f : ℕ → ℕ) (c' : CExpr S₀.signature)
    (k : ℕ) : NoLitSel (((renameMembers f (wordTurns ws' trL base c')).lookup k).getD (.lit [])) := by
  cases h : (renameMembers f (wordTurns ws' trL base c')).lookup k with
  | none => rfl
  | some σ =>
      obtain ⟨p, hp, rfl⟩ := exists_mem_of_lookup _ h
      unfold renameMembers wordTurns at hp
      simp only [List.map_map, List.mem_map] at hp
      obtain ⟨e, -, rfl⟩ := hp
      exact noLitSel_map f _ (noLitSel_wordTurnAt ws' trL base e.1 e.2.2)

end NoLit

section Data

variable {L'' : PlanarCounting.Statement.ExactFieldPresentation} {S₀ : RecordDatum L''} {RT' : RecordDatum L''} {H' : Type} [Group H'] [Fintype H']
  (T' : LiftedLetters RT' S₀.letters H') (lo' : Letter → Fin S₀.letters) (tl' : Letter → H' → Letter)
  (hr' : ∀ l a, RT'.readerCount (T'.lo l a) = S₀.readerCount a) (P' : DecoProgram)

/-- **The data of a term without explicit letters are references.** -/
theorem selDataL_inl : ∀ (σ : DecoSel S₀ ℕ) (ls : List H'), NoLitSel σ →
    ∀ sd ∈ selDataL T' lo' tl' hr' P' σ ls, ∃ dl, sd = .inl dl
  | .lit s, ls, h, sd, hsd => by
      change s = [] at h
      subst h
      simp [selDataL, LiftedLetters.selWordL] at hsd
  | .ref j m b, ls, _, sd, hsd => by
      simp only [selDataL, List.mem_map] at hsd
      obtain ⟨t, -, rfl⟩ := hsd
      exact ⟨_, rfl⟩
  | .cat x y, ls, h, sd, hsd => by
      simp only [selDataL, List.mem_append] at hsd
      rcases hsd with hsd | hsd
      · exact selDataL_inl x ls h.1 sd hsd
      · exact selDataL_inl y _ h.2 sd hsd
  | .dupRef _ _ _ _, _, _, sd, hsd => by simp [selDataL] at hsd

/-- **The turn data of an oracle table whose values have no explicit letter are references.** -/
theorem turnDataL_inl (turns' : List (ℕ × DecoSel S₀ ℕ)) (lifts : List (List H'))
    (hno : ∀ k, NoLitSel ((turns'.lookup k).getD (.lit []))) :
    ∀ (c' : CExpr S₀.signature) (off : ℕ), ∀ sd ∈ turnDataL T' lo' tl' hr' turns' lifts P' c' off, ∃ dl, sd = .inl dl
  | .comp f g, off, sd, hsd => by
      simp only [turnDataL, List.mem_append] at hsd
      rcases hsd with hsd | hsd
      · exact turnDataL_inl turns' lifts hno f off sd hsd
      · exact turnDataL_inl turns' lifts hno g _ sd hsd
  | .tensor f g, off, sd, hsd => by
      simp only [turnDataL, List.mem_append] at hsd
      rcases hsd with hsd | hsd
      · exact turnDataL_inl turns' lifts hno f off sd hsd
      · exact turnDataL_inl turns' lifts hno g _ sd hsd
  | .table _ _ _, off, sd, hsd => selDataL_inl T' lo' tl' hr' P' _ _ (hno off) sd hsd
  | .identity _, off, sd, hsd => selDataL_inl T' lo' tl' hr' P' _ _ (hno off) sd hsd
  | .cup _, off, sd, hsd => selDataL_inl T' lo' tl' hr' P' _ _ (hno off) sd hsd
  | .cap _, off, sd, hsd => selDataL_inl T' lo' tl' hr' P' _ _ (hno off) sd hsd
  | .occ _, _, sd, hsd => by simp [turnDataL] at hsd
  | .read _, _, sd, hsd => by simp [turnDataL] at hsd
  | .select _, _, sd, hsd => by simp [turnDataL] at hsd

/-- **No turn slot of such a table is explicit.** -/
theorem turnLit_none (turns' : List (ℕ × DecoSel S₀ ℕ)) (lifts : List (List H'))
    (hno : ∀ k, NoLitSel ((turns'.lookup k).getD (.lit []))) (c' : CExpr S₀.signature) (m : ℕ) :
    turnLit (turnDataL T' lo' tl' hr' turns' lifts P' c' 0) m = none := by
  unfold turnLit
  cases h : (turnDataL T' lo' tl' hr' turns' lifts P' c' 0)[m]? with
  | none => rfl
  | some sd =>
      obtain ⟨dl, rfl⟩ := turnDataL_inl T' lo' tl' hr' P' turns' lifts hno c' 0 sd (List.mem_of_getElem? h)
      rfl

end Data

end SymPlGH.Paper.Section14Record
