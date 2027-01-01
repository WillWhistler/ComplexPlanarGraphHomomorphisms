module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesChains
public import SymPlGH.Even.Direct.Route.RouteSlotKinds
public import SymPlGH.Even.Direct.LetterFitBridge

/-!
# The typed letters of the turn slots are the read letters at the lifts of the readers (Section 14.10, Step
'decorations')

At a word node read at a right lift whose turn coordinates are the reader slots of its expansion and carry at the lifts
the readers of the typed letters of the data of its turn slots (`NodeKindFit`), the typed letters of those data are the
read letters of its expansion typed at the lifts of the readers (`map_slotLetter_of_kindFit`). Word node by word node, the typed letters of the data of the turn
slots of an expression are the read letters of its word nodes at the lifts of their readers (`nodeReadLetters`,
`map_slotLetter_turnDataL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The read letters of the word nodes of an expression at the lifts of their readers**, word node by word node in
the order of the word nodes, each read at its right lift (as `slotLiftsC`): the read letters of the expansion of the
node typed at the lifts of its readers. -/
def nodeReadLetters : H → CExpr R₀.signature → List (Fin RT.letters)
  | ρ, .comp f g => nodeReadLetters ρ f ++ nodeReadLetters ρ g
  | ρ, .tensor f g => nodeReadLetters ((EvenProg.outPC T X ws g)⁻¹ * ρ) f ++ nodeReadLetters ρ g
  | ρ, .table l s t => nodeReadAt ρ (.table l s t)
  | ρ, .identity q => nodeReadAt ρ (.identity q)
  | ρ, .cup q => nodeReadAt ρ (.cup q)
  | ρ, .cap q => nodeReadAt ρ (.cap q)
  | _, .occ _ => []
  | _, .read _ => []
  | _, .select _ => []
where
  /-- The read letters of the expansion of a node typed at the lifts of its readers. -/
  nodeReadAt (ρ : H) (J : CExpr R₀.signature) : List (Fin RT.letters) :=
    match CExpr.expandVars X ws J with
    | some (E, _) => List.zipWith (fun l a => T.lo l a) (T.readLifts ρ E.2.2) (Expr.readLetters E.2.2)
    | none => []

/-- **The read letters of an expression at the lifts of its readers are the readers of the kinds at its reader
slots.** -/
theorem forall₂_liftKinds_readLetters (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v) :
    List.Forall₂ (fun p x => (T.liftKinds ρ e).getD p .unit = .reader x) (readSlots e)
      (List.zipWith (fun l a => T.lo l a) (T.readLifts ρ e) (Expr.readLetters e)) := by
  rw [T.readLifts_eq]
  have key : ∀ (ps : List ℕ) (as : List (Fin R₀.letters)),
      List.Forall₂ (fun p a => (Expr.kindIdx e).getD p 0 = a.succ) ps as →
      List.Forall₂ (fun p x => (T.liftKinds ρ e).getD p .unit = .reader x) ps
        (List.zipWith (fun l a => T.lo l a) (ps.map fun p => (T.liftLifts ρ e).getD p 1) as) := by
    intro ps as h
    induction h with
    | nil => exact List.Forall₂.nil
    | cons hpa _ ih => exact List.Forall₂.cons (liftKind_of_kindIdx T ρ e hpa) ih
  exact key _ _ (kindIdx_readSlots e)

theorem eq_of_forall₂_reader {K : ℕ → LabShape RT.letters} :
    ∀ {ps : List ℕ} {l₁ l₂ : List (Fin RT.letters)},
      List.Forall₂ (fun p x => K p = .reader x) ps l₁ → List.Forall₂ (fun p x => K p = .reader x) ps l₂ → l₁ = l₂
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => by
      rw [LabShape.reader.inj (h₁.symm.trans h₂), eq_of_forall₂_reader t₁ t₂]

variable (wp : CExpr R₀.signature → List ℕ) (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram)
  (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- **The typed letters of the data of the turn slots of a word node are its read letters at the lifts of its
readers**: at a node whose turn coordinates are the reader slots of its expansion and whose kinds fit the
typed letters of its data. -/
theorem map_slotLetter_of_kindFit {ρ : H} {J : CExpr R₀.signature} {off : ℕ}
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws J = some (E, ps))
    (hwp : wp J = readSlots E.2.2) (hk : NodeKindFit T X ws wp tl loT hreaders₀ turns P ρ J off) :
    (selDataL T X.letterOf tl hreaders₀ P ((turns.lookup off).getD (.lit []))
        (nodeSlotLifts T X ws wp ρ J)).map (slotLetter loT) =
      List.zipWith (fun l a => T.lo l a) (T.readLifts ρ E.2.2) (Expr.readLetters E.2.2) := by
  have h := hk E ps hE
  rw [hwp] at h
  have h' : List.Forall₂ (fun p x => (T.liftKinds ρ E.2.2).getD p .unit = .reader x) (readSlots E.2.2)
      ((selDataL T X.letterOf tl hreaders₀ P ((turns.lookup off).getD (.lit []))
        (nodeSlotLifts T X ws wp ρ J)).map (slotLetter loT)) :=
    (List.forall₂_map_right_iff (R := fun p x => (T.liftKinds ρ E.2.2).getD p .unit = .reader x)
      (f := slotLetter loT)).mpr h
  exact eq_of_forall₂_reader h' (forall₂_liftKinds_readLetters T ρ E.2.2)

/-- **The typed letters of the data of the turn slots of an expression are the read letters of its word nodes at the
lifts of their readers**: at an expression read at the right lift `ρ` from the offset `off`, the lifts
`lifts` holding from `off` on those of the turn coordinates of its word nodes, every word node expanding with its turn
coordinates the reader slots of its expansion, and the kinds fitting the typed letters of the data (`KindsFitC`). -/
theorem map_slotLetter_turnDataL (lifts : List (List H)) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ),
      (∀ k < nWord c, lifts.getD (off + k) [] = (slotLiftsC T X ws wp (EvenProg.outPC T X ws) ρ c).getD k []) →
      WordNodesFit T X ws (fun _ J _ => ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
        CExpr.expandVars X ws J = some (E, ps) ∧ wp J = readSlots E.2.2) ρ c off →
      KindsFitC T X ws wp tl loT hreaders₀ turns P ρ c off →
      (turnDataL T X.letterOf tl hreaders₀ turns lifts P c off).map (slotLetter loT) = nodeReadLetters T X ws ρ c
  | ρ, .comp f g, off, hl, h, hk => by
      simp only [turnDataL, nodeReadLetters, List.map_append]
      rw [map_slotLetter_turnDataL lifts ρ f off (fun k hk => by
          rw [hl k (by simp only [nWord]; omega)]
          simp only [slotLiftsC, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by rw [length_slotLiftsC]; exact hk)]) h.1 hk.1,
        map_slotLetter_turnDataL lifts ρ g _ (fun k hk => by
          rw [show off + nWord f + k = off + (nWord f + k) by omega, hl _ (by simp only [nWord]; omega)]
          simp only [slotLiftsC, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by rw [length_slotLiftsC]; omega), length_slotLiftsC,
            show nWord f + k - nWord f = k by omega]) h.2 hk.2]
  | ρ, .tensor f g, off, hl, h, hk => by
      simp only [turnDataL, nodeReadLetters, List.map_append]
      rw [map_slotLetter_turnDataL lifts _ f off (fun k hk => by
          rw [hl k (by simp only [nWord]; omega)]
          simp only [slotLiftsC, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by rw [length_slotLiftsC]; exact hk)]) h.1 hk.1,
        map_slotLetter_turnDataL lifts ρ g _ (fun k hk => by
          rw [show off + nWord f + k = off + (nWord f + k) by omega, hl _ (by simp only [nWord]; omega)]
          simp only [slotLiftsC, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by rw [length_slotLiftsC]; omega), length_slotLiftsC,
            show nWord f + k - nWord f = k by omega]) h.2 hk.2]
  | ρ, .table l s t, off, hl, h, hk => by
      obtain ⟨E, ps, hE, hwp⟩ := h
      have h0 := hl 0 (by simp [nWord])
      simp only [Nat.add_zero, slotLiftsC] at h0
      simp only [turnDataL, nodeReadLetters, nodeReadLetters.nodeReadAt, hE, h0]
      exact map_slotLetter_of_kindFit T X ws wp turns P tl loT hreaders₀ hE hwp hk
  | ρ, .identity q, off, hl, h, hk => by
      obtain ⟨E, ps, hE, hwp⟩ := h
      have h0 := hl 0 (by simp [nWord])
      simp only [Nat.add_zero, slotLiftsC] at h0
      simp only [turnDataL, nodeReadLetters, nodeReadLetters.nodeReadAt, hE, h0]
      exact map_slotLetter_of_kindFit T X ws wp turns P tl loT hreaders₀ hE hwp hk
  | ρ, .cup q, off, hl, h, hk => by
      obtain ⟨E, ps, hE, hwp⟩ := h
      have h0 := hl 0 (by simp [nWord])
      simp only [Nat.add_zero, slotLiftsC] at h0
      simp only [turnDataL, nodeReadLetters, nodeReadLetters.nodeReadAt, hE, h0]
      exact map_slotLetter_of_kindFit T X ws wp turns P tl loT hreaders₀ hE hwp hk
  | ρ, .cap q, off, hl, h, hk => by
      obtain ⟨E, ps, hE, hwp⟩ := h
      have h0 := hl 0 (by simp [nWord])
      simp only [Nat.add_zero, slotLiftsC] at h0
      simp only [turnDataL, nodeReadLetters, nodeReadLetters.nodeReadAt, hE, h0]
      exact map_slotLetter_of_kindFit T X ws wp turns P tl loT hreaders₀ hE hwp hk
  | _, .occ _, _, _, _, _ => rfl
  | _, .read _, _, _, _, _ => rfl
  | _, .select _, _, _, _, _ => rfl

/-! ## At the oracle of the base of the route -/

section Members

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (P : DecoProgram)

/-- **Renaming the members of a term keeps the typed letters of its data.** -/
theorem map_slotLetter_selDataL_map (f : ℕ → ℕ) :
    ∀ (σ : DecoSel R₀ ℕ) (ls : List H),
      (selDataL T lo tl hreaders₀ P (σ.map f) ls).map (slotLetter loT) =
        (selDataL T lo tl hreaders₀ P σ ls).map (slotLetter loT)
  | .lit _, _ => rfl
  | .ref j m b, ls => by simp [DecoSel.map, selDataL, slotLetter]
  | .cat x y, ls => by
      simp only [DecoSel.map, selDataL, List.map_append, decoSelLetters_map]
      rw [map_slotLetter_selDataL_map f x ls, map_slotLetter_selDataL_map f y _]
  | .dupRef _ _ _ _, _ => rfl

end Members

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] in
/-- Every word node of an expression is a word node. -/
theorem wordNodesFit_isWordNode (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
    (ws : WordProgram) : ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ),
      WordNodesFit T X ws (fun _ J _ => IsWordNode J) ρ c off
  | ρ, .comp f g, off => ⟨wordNodesFit_isWordNode T X ws ρ f off, wordNodesFit_isWordNode T X ws ρ g _⟩
  | ρ, .tensor f g, off => ⟨wordNodesFit_isWordNode T X ws _ f off, wordNodesFit_isWordNode T X ws ρ g _⟩
  | _, .table _ _ _, _ => trivial
  | _, .identity _, _ => trivial
  | _, .cup _, _ => trivial
  | _, .cap _, _ => trivial
  | _, .occ _, _ => trivial
  | _, .read _, _ => trivial
  | _, .select _, _ => trivial

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

local notation "𝒳" => C.routeExpansion f conj rail table

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

variable {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (Pd : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (c : CExpr (C.datum f conj).signature)
  (tl : Letter → G → Letter) (loT : Letter → Fin RT.letters)

/-- **The typed letters of the turn slots of the oracle of the base of the route are the read letters of the word
nodes at the lifts of their readers**, its members shifted by `M`, when the kinds of the table fit at
every word node (`KindsFitC`) and the expression expands. -/
theorem map_slotLetter_routeTurnData (M : ℕ)
    (hk : KindsFitC TL (𝒳) ws (turnCoords (𝒳) (𝒸) ws) tl loT hreaders₀ turns Pd 1 c 0)
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ} (hE : CExpr.expandVars (𝒳) ws c = some (E, ps)) :
    (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0).map (slotLetter loT) =
      nodeReadLetters TL (𝒳) ws 1 c := by
  have hk' : KindsFitC TL (𝒳) ws (turnCoords (𝒳) (𝒸) ws) tl loT hreaders₀ (renameMembers (· + M) turns) Pd 1 c 0 := by
    refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0 hk
    intro E' ps' hE'
    have h1 := h E' ps' hE'
    have hm : (selDataL TL (𝒳).letterOf tl hreaders₀ Pd
        (((renameMembers (· + M) turns).lookup off).getD (.lit []))
        (nodeSlotLifts TL (𝒳) ws (turnCoords (𝒳) (𝒸) ws) ρ J)).map (slotLetter loT) =
        (selDataL TL (𝒳).letterOf tl hreaders₀ Pd ((turns.lookup off).getD (.lit []))
          (nodeSlotLifts TL (𝒳) ws (turnCoords (𝒳) (𝒸) ws) ρ J)).map (slotLetter loT) := by
      unfold renameMembers
      rw [lookup_map_snd_members]
      cases turns.lookup off with
      | none => rfl
      | some σ => exact map_slotLetter_selDataL_map TL _ tl loT hreaders₀ Pd _ σ _
    refine (List.forall₂_map_right_iff (R := fun p x => (TL.liftKinds ρ E'.2.2).getD p .unit = .reader x)
      (f := slotLetter loT)).mp ?_
    rw [hm]
    exact (List.forall₂_map_right_iff (R := fun p x => (TL.liftKinds ρ E'.2.2).getD p .unit = .reader x)
      (f := slotLetter loT)).mpr h1
  refine map_slotLetter_turnDataL TL (𝒳) ws _ _ Pd tl loT hreaders₀ _ 1 c 0 (fun k _ => by rw [Nat.zero_add])
    ?_ hk'
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0 (WordNodesFit.and 1 c 0
    (wordNodesFit_expands TL (𝒳) ws c 1 0 hE) (wordNodesFit_isWordNode TL (𝒳) ws 1 c 0))
  obtain ⟨⟨E', ps', hE'⟩, hJ⟩ := h
  exact ⟨E', ps', hE', turnCoords_eq_readSlots (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) J hJ hE'⟩

end Route

end SymPlGH.Paper.Section14Record
