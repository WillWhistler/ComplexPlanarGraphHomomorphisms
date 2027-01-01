module

public import SymPlGH.Even.Direct.Cut.CutMovedSlots
public import SymPlGH.Even.Direct.Route.RouteMergedRails
public import SymPlGH.Even.Direct.Elim.ElimTyping

/-!
# The merged values of the rail keys of the route with sharing

Lemmas 14.22, 14.23, 14.36 and 14.37 (the rails are put back into the values of the keys).

At a key with a rail the origin is the word node of an owner (the pieces of the ports carry no rail), whose read
items, pieces and segments are cut alike, piece by piece (`railKey_triples`). So when its pieces are pure the merged
value has the slots of the value of the instrumented elimination off the rails and its letters on the rails
(`compactSlotsOff_railKey`, `mergedSlotDataOff_railKey`), and the blocks off the rails of its stretches read the
letters of the stretches (`railKey_blocksAligned`). At an input the merged value has the slots of the read items of
the source word off the rails, so its data are typed where the solutions of the cut graph in `H` put the letters of the
read items at the lifts the merged value reads them at (`datumTyped_of_slotsOff_lifts`, `inputSlots_puts`,
`mergedInputsTyped`); a solution in `RT.Perms ⋊ H` read on the twists is one in `H` (`pathSol_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.Algorithm.Bands
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Terms without repeated references and the blocks of pure stretches -/

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A concatenation of terms without repeated references has none. -/
theorem noDupRef_catTerms {M : Type} : ∀ l : List (DecoSel R M), (∀ x ∈ l, NoDupRef x) → NoDupRef (catTerms l)
  | [], _ => trivial
  | x :: l, h => ⟨h x List.mem_cons_self, noDupRef_catTerms l fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

variable {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) (rail : Letter → Bool)

/-- A piece term has no repeated reference. -/
theorem noDupRef_pieceTerm (τ : DecoSel R ℕ) : ∀ q : KeyPiece R, NoDupRef (pieceTerm P dv rail τ q)
  | .inl _ => trivial
  | .inr (w, b, s, e, p) => by
      refine noDupRef_catTerms _ fun x hx => ?_
      obtain ⟨⟨f, y, n, k⟩, -, rfl⟩ := List.mem_map.mp hx
      cases f with
      | true => exact noDupRef_of_pathTerm _ (pathTerm_refSliceM P dv _ _ _ _ _)
      | false =>
          simp only [blockTerm]
          split
          · exact noDupRef_of_pathTerm _ (pathTerm_refSliceM P dv _ _ _ _ _)
          · exact noDupRef_of_pathTerm _ (pathTerm_refSliceM P dv _ _ _ _ _)

/-- **A merged value repeats no reference** when the compact value repeats none. -/
theorem noDupRef_mergeKey (τ : DecoSel R ℕ) (pieces : List (KeyPiece R)) (h : NoDupRef τ) :
    NoDupRef (mergeKey P dv rail τ pieces) := by
  unfold mergeKey
  split
  · exact noDupRef_catTerms _ fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      exact noDupRef_pieceTerm P dv rail τ q
  · exact (noDupRef_map_iff _ τ).mpr h

end Generic

/-! ## The inputs of the instrumented elimination repeat no reference -/

section InputsNoDup

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The inputs of a pass have no repeated references. -/
theorem passInputs_noDup (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)
    (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
    (transportLabel : ℕ) : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
      ∀ t ∈ passInputs (R := R) NT ws ra cutsAt segs cw cv transportLabel r offW offV ms, NoDupRef t.2
  | .coupon l s t, offW, offV, ms => by
      intro x hx
      simp only [passInputs] at hx
      split_ifs at hx
      · rw [List.mem_singleton.mp hx]
        exact segSel_noDupRef _ _
      · exact absurd hx List.not_mem_nil
  | .identity _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | .cup _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | .cap _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | .comp f g, offW, offV, ms => by
      intro x hx
      simp only [passInputs, List.mem_append] at hx
      rcases hx with hx | hx
      · exact passInputs_noDup NT ws ra cutsAt segs cw cv transportLabel f _ _ _ x hx
      · exact passInputs_noDup NT ws ra cutsAt segs cw cv transportLabel g _ _ _ x hx
  | .tensor f g, offW, offV, ms => by
      intro x hx
      simp only [passInputs, List.mem_append] at hx
      rcases hx with hx | hx
      · exact passInputs_noDup NT ws ra cutsAt segs cw cv transportLabel f _ _ _ x hx
      · exact passInputs_noDup NT ws ra cutsAt segs cw cv transportLabel g _ _ _ x hx

variable {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
  (T : ReplayTable K) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)

/-- **The input values of the elimination run on the inputs have no repeated reference.** -/
theorem turnsNoDup_inputsW (p : MacroState) : TurnsNoDup (inputsW X NT T Dd transportLabel p) := by
  have hnodes : ∀ (base : ℕ) (vs : List MacroVertex), ∀ z ∈ nodesFrom X NT T Dd.progOf Dd.addrOf Dd.raOf
      (decoCapOf NT Dd) (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT))
      (decoInputsOf NT Dd transportLabel) (decoCarriedOf X NT T Dd) p base vs, TurnsNoDup z.2 := by
    intro base vs
    induction vs generalizing base with
    | nil => intro z hz; exact absurd hz List.not_mem_nil
    | cons v vs ih =>
        intro z hz
        simp only [nodesFrom, List.mem_cons] at hz
        rcases hz with rfl | hz
        · intro t ht
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          refine (noDupRef_map_iff _ t'.2).mpr ?_
          unfold decoInputsOf at ht'
          split at ht'
          · exact absurd ht' List.not_mem_nil
          · exact passInputs_noDup NT _ _ _ _ _ _ transportLabel _ 0 0 [] t' ht'
        · exact ih _ z hz
  unfold inputsW finalW
  exact turnsNoDup_closeNodesW _ (turnsNoDup_eliminateW _ _ _ _ _ (hnodes 0 _))

/-- **The input value of a key of the instrumented elimination has no repeated reference.** -/
theorem noDupRef_inputsOf {p : MacroState} {off : ℕ} {σ : DecoSel R AccTerm}
    (h : (inputsOf X NT T Dd hpos transportLabel coreOf rail p).lookup off = some σ) : NoDupRef σ := by
  have hm := mem_of_lookup _ off σ h
  unfold inputsOf at hm
  obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hm
  split at ht
  · obtain ⟨σ', hσ', he⟩ := Option.map_eq_some_iff.mp ht
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    exact turnsNoDup_inputsW X NT T Dd transportLabel p (t.1, σ') (mem_of_lookup _ _ _ hσ')
  · exact absurd ht (by simp)

/-- The compact inputs at an offset have no repeated references. -/
theorem noDupRef_compactInputs (c : CutReads R) (n off : ℕ) :
    NoDupRef (((compactInputs c.build n).lookup off).getD (.lit [])) := by
  rw [lookup_compactInputs, lookup_build_inputs]
  cases c.inputs.lookup off with
  | none => trivial
  | some sg =>
      refine noDupRef_shiftRefs _ _ ?_
      cases sg <;> trivial

end InputsNoDup

/-! ## Data on a set of letters -/

section DataOn

/-- A member of a zip with a function comes from members of the two lists. -/
theorem exists_mem_of_mem_zipWith {α β γ : Type} (f : α → β → γ) : ∀ {l : List α} {l' : List β} {x : γ},
    x ∈ List.zipWith f l l' → ∃ a ∈ l, ∃ b ∈ l', x = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', x, h => by
      rw [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
      · obtain ⟨a', ha', b', hb', rfl⟩ := exists_mem_of_mem_zipWith f h
        exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', rfl⟩

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {TL : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = R₀.readerCount a}
  {τ' : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act R₀.readerCount hreaders τ')
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (lo : Letter → Fin R₀.letters) {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **The data of a value whose slots are letters on the rails read letters of a set containing the rails.** -/
theorem letter_mem_of_slots_rails (hlo : ∀ x l, loT (tl x l) = TL.lo l (lo x))
    (hmate : ∀ x, TL.σ (lo (dualLetter x)) = (TL.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram)
    (rail : Letter → Bool) (q : Fin RT.letters → Bool) (hrs : ∀ (m : H) (x : Letter), rail x = true →
      q (TL.lo m (lo x)) = true)
    (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H)
    (hS : ∀ x ∈ slotDataM hτ pv P σ, ∃ y, x = .inl y ∧ rail y.1.1 = true) :
    ∀ d ∈ selDataM hτ pv lo tl P σ ls, q (d.letter loT) = true := by
  intro d hd
  have hk := map_datumKey_selDataM hτ pv lo tl hlo hmate hdual P σ ls
  have hm : datumKey hτ loT d ∈ List.zipWith (slotKey hτ lo) (usedLifts TL lo P σ ls) (slotDataM hτ pv P σ) := by
    rw [← hk]
    exact List.mem_map_of_mem hd
  obtain ⟨u, -, x, hx, he⟩ := exists_mem_of_mem_zipWith _ hm
  obtain ⟨y, rfl, hy⟩ := hS x hx
  rw [letter_eq_keyLetter hτ d, he]
  exact hrs u y.1.1 hy

variable (st : ℕ × ℕ → H × Fin R₀.letters)

/-- Pointwise related lists have related entries at every index. -/
theorem forall₂_getElem? {α β : Type} {Rr : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ Rr l l' → ∀ {k : ℕ} {a : α}, l[k]? = some a →
      ∃ b, l'[k]? = some b ∧ Rr a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hab _, 0, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, hab⟩
  | _, _, .cons _ t, k + 1, _, h => by
      simp only [List.getElem?_cons_succ] at h ⊢
      exact forall₂_getElem? t h

/-- **The data of a value off a set of letters containing the rails are typed where the slots of a value with the
same slots off the rails put their letters at the lifts the value reads them at** (Lemma 14.37): the lift of
the place `k` is the `k`-th lift used by the value. -/
theorem datumTyped_of_slotsOff_lifts (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (lo x)) (hmate : ∀ x, TL.σ (lo (dualLetter x)) = (TL.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram)
    (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H) (rail : Letter → Bool)
    (q : Fin RT.letters → Bool) (hrs : ∀ (m : H) (x : Letter), rail x = true → q (TL.lo m (lo x)) = true)
    (S' : List (SlotDatum hτ)) (hS : List.Forall₂ (SameSlotOff hτ lo rail) (slotDataM hτ pv P σ) S')
    (hput : ∀ (k : ℕ) (a : Letter) (s : ℕ × ℕ) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H),
      S'[k]? = some (.inl ((a, s), x)) → q (TL.lo ((usedLifts TL lo P σ ls).getD k 1) (lo a)) = false →
        PutsAtLift TL lo st a s x.right ((usedLifts TL lo P σ ls).getD k 1)) :
    ∀ d ∈ selDataM hτ pv lo tl P σ ls, q (d.letter loT) = false → DatumTyped TL (fun y => y.right) st loT d := by
  intro d hd hq
  have hkey := map_datumKey_selDataM hτ pv lo tl hlo hmate hdual P σ ls
  obtain ⟨k, hk, hdk⟩ := List.mem_iff_getElem.mp hd
  have hlen : (selDataM hτ pv lo tl P σ ls).length = (slotDataM hτ pv P σ).length := by
    have := congrArg List.length hkey
    simp only [List.length_map, List.length_zipWith, length_usedLifts, ← length_slotDataM hτ pv lo P σ,
      Nat.min_self] at this
    exact this
  have hks : k < (slotDataM hτ pv P σ).length := hlen ▸ hk
  have hku : k < (usedLifts TL lo P σ ls).length := by
    rw [length_usedLifts, ← length_slotDataM hτ pv lo P σ]
    exact hks
  have e1 := congrArg (fun l => l[k]?) hkey
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, hdk, Option.map_some] at e1
  rw [List.getElem?_zipWith, List.getElem?_eq_getElem hks, List.getElem?_eq_getElem hku] at e1
  simp only [Option.some.injEq] at e1
  have hul : (usedLifts TL lo P σ ls)[k] = (usedLifts TL lo P σ ls).getD k 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hku]
    rfl
  rw [hul] at e1
  obtain ⟨s', hs', hrel⟩ := forall₂_getElem? hS (List.getElem?_eq_getElem hks)
  generalize (slotDataM hτ pv P σ)[k] = sl at e1 hrel
  cases sl with
  | inr _ =>
      cases d with
      | inl _ => simp [datumKey, slotKey] at e1
      | inr _ => trivial
  | inl y =>
      obtain ⟨⟨a, s⟩, x⟩ := y
      cases d with
      | inr _ => simp [datumKey, slotKey] at e1
      | inl d₀ =>
          simp only [datumKey, slotKey, Sum.inl.injEq, Prod.mk.injEq] at e1
          obtain ⟨⟨hl, hs⟩, hv⟩ := e1
          cases s' with
          | inr _ => exact hrel.elim
          | inl y' =>
              obtain ⟨⟨a', s₂⟩, x'⟩ := y'
              obtain ⟨hla, hoff⟩ := hrel
              have hq' : q (TL.lo ((usedLifts TL lo P σ ls).getD k 1) (lo a)) = false := by
                rw [← hl]
                exact hq
              have hra : rail a = false := by
                cases hr : rail a
                · rfl
                · have h1 := hrs ((usedLifts TL lo P σ ls).getD k 1) a hr
                  rw [hq'] at h1
                  cases h1
              obtain ⟨hs2, hv2⟩ := hoff hra
              have hsame : SameDatum hτ (loT := loT) (.inl d₀)
                  (.inl ((tl a' ((usedLifts TL lo P σ ls).getD k 1), s₂, []), x') :
                    LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) :=
                ⟨by rw [hlo, ← hla]; exact hl, hs.trans hs2, hv.trans hv2⟩
              refine (datumTyped_congr hτ (st := st) hpos hsame).mpr ?_
              have h := hput k a' s₂ x' hs' (by rw [← hla]; exact hq')
              simp only [DatumTyped, hlo]
              exact h

end DataOn

/-! ## The piece at an input -/

section InputPieces

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (transportLabel : ℕ) (p : MacroState)

/-- Every input piece of a pass is a raw piece. -/
theorem passInputPieces_inr : ∀ (r : Recipe) (offW : ℕ), ∀ x ∈ passInputPieces (R := R) NT Dd transportLabel p r offW,
    ∃ w b s e f, x.2 = .inr (w, b, s, e, f)
  | .coupon l s t, offW => by
      intro x hx
      simp only [passInputPieces] at hx
      split_ifs at hx
      · rw [List.mem_singleton.mp hx]
        exact ⟨_, _, _, _, _, rfl⟩
      · exact absurd hx List.not_mem_nil
  | .identity _, _ => fun _ h => absurd h List.not_mem_nil
  | .cup _, _ => fun _ h => absurd h List.not_mem_nil
  | .cap _, _ => fun _ h => absurd h List.not_mem_nil
  | .comp f g, offW => by
      intro x hx
      simp only [passInputPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · exact passInputPieces_inr f _ x hx
      · exact passInputPieces_inr g _ x hx
  | .tensor f g, offW => by
      intro x hx
      simp only [passInputPieces, List.mem_append] at hx
      rcases hx with hx | hx
      · exact passInputPieces_inr f _ x hx
      · exact passInputPieces_inr g _ x hx

/-- **An input has at most one piece, a stretch.** -/
theorem inputPieces_le_one (o : KeyOrigin) :
    (inputPieces (R := R) NT Dd transportLabel p o).length ≤ 1 ∧
      ∀ π ∈ inputPieces (R := R) NT Dd transportLabel p o, ∃ w b s e x, π = .inr (w, b, s, e, x) := by
  cases o with
  | word vi k =>
      simp only [inputPieces]
      split
      · rename_i r _
        cases h : (passInputPieces (R := R) NT Dd transportLabel p r 0).lookup k with
        | none => exact ⟨by simp [numberPieces], fun _ h' => by simp [numberPieces] at h'⟩
        | some y =>
            obtain ⟨w, b, s, e, f, hy⟩ := passInputPieces_inr NT Dd transportLabel p r 0 (k, y) (mem_of_lookup _ _ _ h)
            simp only at hy
            subst hy
            cases f
            · exact ⟨by simp [numberPieces], fun π h' => by
                simp [numberPieces] at h'
                exact ⟨_, _, _, _, _, h'⟩⟩
            · exact ⟨by simp [numberPieces], fun π h' => by
                simp [numberPieces] at h'
                exact ⟨_, _, _, _, _, h'⟩⟩
      · exact ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩
  | rotCup _ _ => exact ⟨by simp [inputPieces], fun _ h => by simp [inputPieces] at h⟩
  | rotCap _ _ => exact ⟨by simp [inputPieces], fun _ h => by simp [inputPieces] at h⟩
  | ribCap _ _ _ _ => exact ⟨by simp [inputPieces], fun _ h => by simp [inputPieces] at h⟩

end InputPieces

/-! ## Solutions read through a homomorphism -/

section Map

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The values of the cut graph read through a homomorphism: the letter and the start kept, the member mapped. -/
def mapVal {G G' : Type} [Group G] [Group G'] (φ : G →* G') (v : CEnd → CutValG G) : CEnd → CutValG G' :=
  fun e => ((v e).1, (v e).2.1, φ (v e).2.2)

/-- **A solution of the cut graph read through a homomorphism is a solution at the images of the leaves.** -/
theorem pathSol_map {p : MacroState} {G G' : Type} [Group G] [Group G'] (φ : G →* G') {leaf : ℕ → G}
    {v : CEnd → CutValG G} (h : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v) :
    PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (fun j => φ (leaf j)) (mapVal φ v) where
  letter e he e' h' := by
    simp only [mapVal, h.letter e he e' h']
  join e he e' h' := by
    have hj := h.join e he e' h'
    have hφ := AccTerm.eval_monoidHom φ leaf (fun _ => 1)
      (joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p e)
    simp only [map_one] at hφ
    simp only [mapVal, hj, map_mul, hφ]
  start e he hs := by
    simp only [mapVal, h.start e he hs, startValue, map_one]

/-- The slots of read items, one per item. -/
theorem getElem?_flatMap_readSlot {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G) :
    ∀ (l : List (ReadItem R)) (k : ℕ), (l.flatMap (readSlot leaf v))[k]? =
      l[k]?.map fun it => match it with
        | .letter e d g => .inr (if d then dualLetter (v e).1 else (v e).1, (v e).2.1,
            g.eval leaf (fun _ => 1) * (v e).2.2)
        | .lit s => .inl s
  | [], _ => rfl
  | it :: l, 0 => by cases it <;> rfl
  | it :: l, k + 1 => by
      cases it <;> simp only [List.flatMap_cons, readSlot, List.singleton_append, List.getElem?_cons_succ] <;>
        exact getElem?_flatMap_readSlot leaf v l k

end Map

section KeyRoute

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T in
/-- **A key with a rail is read piece by piece** (Lemmas 14.22, 14.23 and 14.37): at every leaf
assignment in any group a
solution of the cut graph whose values at the coordinates are off the rails, and pieces cut alike with the read items
of the key and the segments of its compact value, the read items reading the letters of the stretches, the stretches
reading the same letters over the program with the standalone nodes, and the reference of every part the run of the
values of its segment. -/
theorem railKey_triples
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {origT : ℕ → List (KeyPiece R)} {off : ℕ} {σ : DecoSel R AccTerm}
    (horig : origT off = (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p)).getD [])
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ)
    (hra : (origT off).any (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) =
        true)
    {G : Type} [Group G] (leaf : ℕ → G) :
    ∃ v : CEnd → CutValG G,
      PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf v ∧
      (∀ x ∈ (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).vals leaf, rail x.1 = false) ∧
      ∃ ts : List (List (ReadItem R) × RawPiece R × List (ReadSeg R)),
        keyRead X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p off =
          ts.flatMap Prod.fst ∧
        origT off = numberPieces 0 (ts.map fun t => t.2.1) ∧
        ((compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc
          p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length).lookup off).getD (.lit []) =
          (joinSels ((ts.flatMap fun t => t.2.2).map (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).segSel)).shiftRefs
            ((termDeco NT listOne tsrc rail p).prog p).length ∧
        (∀ t ∈ ts, PieceTriple rail leaf v ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
          coreOf rail listOne tsrc p TP ss rd).vals leaf) ((termDeco NT listOne tsrc rail p).prog p) t) ∧
        ((∀ t ∈ ts, ∃ q, t.2.1 = .inr q) ∨ ts.length ≤ 1) ∧
        (∀ t ∈ ts, ∀ w b s e f, t.2.1 = .inr (w, b, s, e, f) →
          ((decoWordAt (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
            listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) w b).drop s).take (e - s) =
            ((decoWordAt ((termDeco NT listOne tsrc rail p).prog p) w b).drop s).take (e - s)) ∧
        ∀ k sg, (ts.flatMap fun t => t.2.2)[k]? = some sg → (∃ st len rev d g, sg = .run st len rev d g) →
          ∃ j m b', leafRef ((joinSels ((ts.flatMap fun t => t.2.2).map (cutReadsOf X NT T (termDeco NT listOne tsrc
            rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).segSel)).shiftRefs
              ((termDeco NT listOne tsrc rail p).prog p).length) k = some (j, m, b') ∧
            DecoSel.slots (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
              rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) (groupWordValue
              (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
              rd).members.1 leaf)
              (.ref j (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
                rail listOne tsrc p TP ss rd).members.1 leaf m) b' : DecoSel R G) =
              segSlots leaf ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
                listOne tsrc p TP ss rd).vals leaf) sg := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  set c := cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hc
  set pv := groupWordValue c.members.1 leaf with hpv
  have hroot : c.root < c.wp.length := root_cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP
  obtain ⟨o, ho⟩ := exists_lookup_of_keys _ _ hkeys.symm off σ hσ
  obtain ⟨v, hv, hvals, -⟩ := vals_cutReadsOf_of_sol (TP := TP) hseg hss hrd hC hE hF hRl hpr leaf (hC.sol leaf)
  have hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1 :=
    letters_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
      (fun e he => by
        obtain ⟨s, hs, hst, hl, -⟩ := hC.starts e he
        exact ⟨s, hs, hst, hl⟩) hv
  have hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true := fun e he hne => by
    rw [hlet e he]
    exact hstart e he hne
  have hvoff : ∀ x ∈ c.vals leaf, rail x.1 = false := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_vals_cutReadsOf (TP := TP) hseg hss hrd hC hE hF hRl hpr hv x hx
    rw [hlet e (mem_endsOf_all he)]
    exact hoff e he
  refine ⟨v, hv, hvoff, ?_⟩
  have hkr : keyRead X NT T Dd hpos transportLabel coreOf rail p off =
      originRead X NT Dd hpos transportLabel coreOf rail p o := by
    simp only [keyRead, ho, Option.map_some, Option.getD_some]
  have hmemk : (off, originSegs X NT Dd hpos transportLabel coreOf rail p o) ∈ c.keys :=
    List.mem_map.mpr ⟨(off, o), mem_of_lookup _ off o ho, rfl⟩
  have hsegs : ∀ sg ∈ originSegs X NT Dd hpos transportLabel coreOf rail p o, sg ∈ c.segs := fun sg hsg =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hmemk, hsg⟩)
  have hturn : ((compactTurns c.build (Dd.prog p).length).lookup off).getD (.lit []) =
      (joinSels ((originSegs X NT Dd hpos transportLabel coreOf rail p o).map c.segSel)).shiftRefs
        (Dd.prog p).length := by
    rw [lookup_compactTurns, lookup_build_turns]
    have e2 : c.keys.lookup off = some (originSegs X NT Dd hpos transportLabel coreOf rail p o) :=
      (lookup_map_snd (originSegs X NT Dd hpos transportLabel coreOf rail p) off _).trans (by rw [ho]; rfl)
    rw [e2]
    rfl
  have href : ∀ k sg, (originSegs X NT Dd hpos transportLabel coreOf rail p o)[k]? = some sg →
      (∃ st len rev d g, sg = .run st len rev d g) →
      ∃ j m b', leafRef ((joinSels ((originSegs X NT Dd hpos transportLabel coreOf rail p o).map c.segSel)).shiftRefs
          (Dd.prog p).length) k = some (j, m, b') ∧
        DecoSel.slots (compactProg c.build (Dd.prog p)) pv (.ref j (pv m) b' : DecoSel R G) =
          segSlots leaf (c.vals leaf) sg := by
    intro k sg hk hrun
    obtain ⟨st, len, rev, d, g, rfl⟩ := hrun
    refine ⟨_, _, _, leafRef_compact c (Dd.prog p).length hk, ?_⟩
    have hsg : ReadSeg.run st len rev d g ∈ c.segs := hsegs _ (List.mem_of_getElem? hk)
    rw [compactProg, show (.ref (runNode (c.runEntry (st, len)).1 (c.runEntry (st, len)).2.1 rev d +
        (Dd.prog p).length) (pv (c.termAddr g)) (!rev) : DecoSel R G) =
        (DecoSel.ref (runNode (c.runEntry (st, len)).1 (c.runEntry (st, len)).2.1 rev d) (pv (c.termAddr g))
          (!rev)).shiftRefs (Dd.prog p).length from rfl, slots_append_shiftRefs]
    exact c.slots_segSel hroot hsg leaf
  rw [horig, ho, Option.map_some, Option.getD_some] at hra
  rw [hkr, horig, ho, Option.map_some, Option.getD_some, hturn]
  cases o with
  | word vi k =>
      cases hvt : (vertexAt p vi).1 with
      | inl _ =>
          simp only [originPieces, hvt, List.any_nil, Bool.false_eq_true] at hra
      | inr r =>
          have hvi := lt_of_vertexAt_inr hvt
          have hlw := fun a ha => length_decoWordAt_owner X NT carries tableSrc stripL transportLabel coreOf chartL
            listOne tsrc rail p hB hvi hvt (a := a) ha
          have htr := fun l s t hcl hl1 htl => transport_segs_ne_nil X NT carries tableSrc stripL transportLabel coreOf
            chartL listOne tsrc rail p hB hvi hvt (l := l) (s := s) (t := t) hcl hl1 htl
          have hP := passTriples X NT Dd hpos transportLabel coreOf rail p vi r (leaf := leaf) (vals := c.vals leaf)
            hRl.dual hrailv hvals hlet hstart hF.addrs hvi hvt (hseg vi hvi r hvt) hlw htr r 0 (fun a ha => ha)
            (fun c hc => hc)
          have hfitsP := passPieces_fits X NT Dd hpos transportLabel coreOf rail p hlw htr r 0 (fun a ha => ha)
            (fun c hc => hc)
          rcases hP.lookup (fun a b c h => ⟨h.1, h.2.1⟩) k with ⟨-, h2, -⟩ |
            ⟨a, b, c', h1, h2, h3, -, -, ts, hI, hRw, hS, hTs, hlit⟩
          · simp only [originPieces, hvt, h2, Option.getD_none, numberPieces, List.any_nil,
              Bool.false_eq_true] at hra
          · simp only [originRead, originPieces, originSegs, hvt, h1, h2, h3, Option.getD_some] at href ⊢
            rw [hS] at href
            have hfitb : ∀ x ∈ b.2, RawFits (Dd.prog p) x := hfitsP (k, b.2) (mem_of_lookup _ k _ h2)
            refine ⟨ts, hI, by rw [hRw], by rw [hS], hTs, hlit, fun t ht w b' s e f hq => ?_, href⟩
            have hf : RawFits (Dd.prog p) t.2.1 := hfitb _ (by rw [hRw]; exact List.mem_map_of_mem ht)
            rw [hq] at hf
            exact decoWordAt_compactProg_of_fits c.build _ hf
  | rotCup q P =>
      refine absurd hra ?_
      rw [Bool.not_eq_true, List.any_eq_false]
      intro x hx
      rw [portOrigin_railFree X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
        hRl hpr hoff c.build (fun _ _ h => KeyOrigin.noConfusion h) x hx]
      decide
  | rotCap q P =>
      refine absurd hra ?_
      rw [Bool.not_eq_true, List.any_eq_false]
      intro x hx
      rw [portOrigin_railFree X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
        hRl hpr hoff c.build (fun _ _ h => KeyOrigin.noConfusion h) x hx]
      decide
  | ribCap q₀ P₀ q₁ P₁ =>
      refine absurd hra ?_
      rw [Bool.not_eq_true, List.any_eq_false]
      intro x hx
      rw [portOrigin_railFree X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
        hRl hpr hoff c.build (fun _ _ h => KeyOrigin.noConfusion h) x hx]
      decide

include T in
/-- **At a key with a rail the merged value of the positions with sharing from the cut graph has the slots of the
value of the instrumented elimination off the rails, and its letters on the rails** (Lemmas 14.22, 14.36 and 14.37), at
every leaf assignment in any group, its members read at the shared group words, when the pieces of the key are pure
and the letters of the program at the ends off the rails are off the rails. -/
theorem compactSlotsOff_railKey
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {origT : ℕ → List (KeyPiece R)} {off : ℕ} {σ : DecoSel R AccTerm}
    (horig : origT off = (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p)).getD [])
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ)
    (hpure : ∀ q ∈ origT off, PiecePure (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail q)
    (hra : (origT off).any (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) =
        true)
    (lo : Letter → Fin R.letters) {G : Type} [Group G] (leaf : ℕ → G) :
    List.Forall₂ (SlotOff lo rail)
      (DecoSel.slots (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) (groupWordValue (cutReadsOf X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf)
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) (groupWordValue (cutReadsOf X NT T
          (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf)
          rail
          (compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) origT off))
      (DecoSel.slots ((termDeco NT listOne tsrc rail p).prog p) (groupWordValue (cutReadsOf X NT T (termDeco NT listOne
        tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf)
        (σ.map (AccTerm.eval leaf (fun _ => 1)))) := by
  obtain ⟨v, hv, hvoff, ts, hI, hRw, hτ, hTs, hlit, hfit, href⟩ := railKey_triples X NT T carries tableSrc stripL hpos
    transportLabel coreOf chartL listOne tsrc rail p hB hC hE hF hRl hpr hseg hstart hoff hkeys TP hss hrd horig hσ hra
    leaf
  have hW := hC.keySlots leaf v hv off σ hσ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
      transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf)
  rw [hW, hI, List.flatMap_assoc, mergedOracle, hτ]
  rw [hRw] at hra hpure ⊢
  simp only [mergeKey, hra, ↓reduceIte, slots_catTerms, List.flatMap_map]
  by_cases hall : ∀ t ∈ ts, ∃ q, t.2.1 = .inr q
  · refine forall₂_slotOff_pieces_id lo rail leaf v _ _ _ _ _ hRl.dual hvoff ts 0 (fun t ht => ⟨hTs t ht, hall t ht⟩)
      hfit hpure fun k' sg hk' => ?_
    rw [Nat.zero_add]
    refine href k' sg hk' ?_
    obtain ⟨t, ht, hsgt⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hk')
    obtain ⟨⟨w, b, s, e, f⟩, hq⟩ := hall t ht
    have hT := hTs t ht
    unfold PieceTriple at hT
    rw [hq] at hT
    obtain ⟨-, -, hrun, hnil, -⟩ := hT
    cases f with
    | true =>
        obtain ⟨st, len, rev, d, g, hS1⟩ := hrun rfl
        rw [hS1, List.mem_singleton] at hsgt
        exact ⟨st, len, rev, d, g, hsgt⟩
    | false => rw [hnil rfl] at hsgt; exact absurd hsgt List.not_mem_nil
  · have hall' : ∃ t ∈ ts, ¬ ∃ q, t.2.1 = .inr q := by
      by_contra h
      exact hall fun t ht => by_contra fun h' => h ⟨t, ht, h'⟩
    obtain ⟨t, ht, hnt⟩ := hall'
    have hts : ts = [t] := by
      rcases hlit with hst | hle
      · exact absurd (hst t ht) hnt
      · match ts, ht, hle with
        | [t'], ht', _ => rw [List.mem_singleton.mp ht']
    subst hts
    obtain ⟨I, π, S⟩ := t
    rcases π with z | q
    · have hT := hTs _ List.mem_cons_self
      obtain ⟨hIz, -⟩ := hT
      dsimp only at hIz
      simp only [List.map_cons, List.map_nil, numberPieces, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, pieceTerm, DecoSel.slots, hIz, List.flatMap_map]
      have hz : ∀ z' : SelWord R,
          List.flatMap (fun a => readSlot leaf v (ReadItem.lit a)) z' = z'.map Sum.inl := by
        intro z'
        induction z' with
        | nil => rfl
        | cons a z' ih => rw [List.flatMap_cons, ih]; rfl
      rw [hz z]
      exact forall₂_slotOff_refl lo rail _
    · exact absurd ⟨q, rfl⟩ hnt

variable {RT : RecordDatum L} {H : Type} [Group H] [Fintype H] {TL : LiftedLetters RT R.letters H}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = R.readerCount a}
  {τ' : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act R.readerCount hreaders τ')

omit [Fintype H] in
/-- Off-rail related slots give off-rail related datum slots. -/
theorem sameSlotOff_slotToDatum (lo : Letter → Fin R.letters) {a b : SlotItem R (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}
    (h : SlotOff lo rail a b) : SameSlotOff hτ lo rail (slotToDatum hτ a) (slotToDatum hτ b) := by
  cases a with
  | inl s =>
      cases b with
      | inl s' => exact h
      | inr _ => exact h.elim
  | inr x =>
      cases b with
      | inl _ => exact h.elim
      | inr y =>
          refine ⟨h.1, fun hr => ?_⟩
          have h2 := h.2 hr
          exact ⟨by rw [h2], by rw [h2]⟩

omit [Fintype H] in
include T in
/-- **At a key with a rail the merged value has the slot data of the value of the instrumented elimination off the
rails and its datum letters on the rails** (Lemmas 14.22, 14.36 and 14.37) at the typed datum, its members read at the
shared group words at a leaf assignment in `RT.Perms ⋊ H`, when the pieces of the key are pure. -/
theorem mergedSlotDataOff_railKey
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {origT : ℕ → List (KeyPiece R)} {off : ℕ} {σ : DecoSel R AccTerm}
    (horig : origT off = (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p)).getD [])
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ)
    (hpure : ∀ q ∈ origT off, PiecePure (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail q)
    (hra : (origT off).any (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) =
        true)
    (lo : Letter → Fin R.letters) (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    List.Forall₂ (SameSlotOff hτ lo rail)
      (slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf) (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) (groupWordValue (cutReadsOf X NT T
          (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf)
          rail
          (compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) origT off))
      (slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf) ((termDeco NT listOne tsrc rail p).prog p)
        (σ.map (AccTerm.eval leaf (fun _ => 1)))) := by
  have h := compactSlotsOff_railKey X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hB hC hE hF hRl hpr hseg hstart hoff hkeys TP hss hrd horig hσ hpure hra lo leaf
  rw [mergedOracle, slotDataM_eq_slots hτ _ _ _ (noDupRef_mergeKey _ _ rail _ _ (noDupRef_compactTurns _ _ off)),
    slotDataM_eq_slots hτ _ _ _ ((noDupRef_map_iff _ σ).mpr
      (noDupRef_decoFinalW X NT T _ hpos transportLabel coreOf rail hσ))]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ hab => sameSlotOff_slotToDatum rail hτ lo hab

/-- **A key with a rail is a key of the instrumented elimination.** -/
theorem exists_value_of_railKey
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    {origT : ℕ → List (KeyPiece R)} {off : ℕ}
    (horig : origT off = (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p)).getD [])
    {Q : DecoProgram} (hra : (origT off).any (pieceHasRail Q rail) = true) :
    ∃ σ, (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ := by
  rw [horig] at hra
  cases ho : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off with
  | none => rw [ho] at hra; simp at hra
  | some o => exact exists_lookup_of_keys _ _ hkeys off o ho

omit [Fintype H] in
include T in
/-- **The merged value of every rail key has the slot data of the value of the instrumented elimination off the
rails and its datum letters on the rails** (Lemmas 14.22, 14.36 and 14.37) at the typed datum, when
the pieces of the keys
are pure: the slot comparison of the merged values of the route with sharing at its rail keys. -/
theorem mergedSlotsOff_cut
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {origT : ℕ → List (KeyPiece R)}
    (horigT : ∀ off, origT off = (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p)).getD [])
    (hpureT : ∀ off, ∀ q ∈ origT off, PiecePure (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail q)
    (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (off : ℕ)
    (hra : (origT off).any (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) =
        true) :
    List.Forall₂ (SameSlotOff hτ X.letterOf rail)
      (slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf) (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) (groupWordValue (cutReadsOf X NT T
          (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf)
          rail
          (compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) origT off))
      (slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf) ((termDeco NT listOne tsrc rail p).prog p)
        ((((decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
          off).getD (.lit [])).map (AccTerm.eval leaf (fun _ => 1)))) := by
  obtain ⟨σ, hσ⟩ := exists_value_of_railKey X NT T hpos transportLabel coreOf listOne tsrc rail p hkeys (horigT off) hra
  rw [hσ, Option.getD_some]
  exact mergedSlotDataOff_railKey X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hτ hB hC hE hF hRl hpr hseg hstart hoff hkeys TP hss hrd (horigT off) hσ (hpureT off) hra X.letterOf leaf

include T in
/-- **A solution of the cut graph at every leaf assignment in any group** carrying the letters of the program at the
ends, read by the reads of the cut graph at the coordinates of the ends off the rails, whose values there are off the
rails when the letters of the program at the ends off the rails are. -/
theorem cutSolution_facts
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {G : Type} [Group G] (leaf : ℕ → G) :
    ∃ v : CEnd → CutValG G,
      PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf v ∧
      (∀ e ∈ endsOf rail p, ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).vals leaf)[cutCoord rail p e false]? = some (v e)) ∧
      (∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter (termDeco NT listOne tsrc rail p) p e).1) ∧
      ∀ x ∈ (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).vals leaf, rail x.1 = false := by
  obtain ⟨v, hv, hvals, -⟩ := vals_cutReadsOf_of_sol (TP := TP) hseg hss hrd hC hE hF hRl hpr leaf (hC.sol leaf)
  have hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter (termDeco NT listOne tsrc rail p) p e).1 :=
    letters_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
      (fun e he => by
        obtain ⟨s, hs, hst, hl, -⟩ := hC.starts e he
        exact ⟨s, hs, hst, hl⟩) hv
  refine ⟨v, hv, hvals, hlet, fun x hx => ?_⟩
  obtain ⟨e, he, rfl⟩ := mem_vals_cutReadsOf (TP := TP) hseg hss hrd hC hE hF hRl hpr hv x hx
  rw [hlet e (mem_endsOf_all he)]
  exact hoff e he

/-- The leaf reference of a shifted reference is shifted. -/
theorem leafRef_ref_shift (j n m : ℕ) (b : Bool) :
    leafRef ((DecoSel.ref j m b : DecoSel R ℕ).shiftRefs n) 0 = some (j + n, m, b) := rfl

include T in
/-- **At every input the merged value of the positions with sharing from the cut graph has the slots of the input of
the instrumented elimination off the rails, and its letters on the rails**
(Lemmas 14.22, 14.36 and 14.37), at every leaf
assignment in any group, its members read at the shared group words, when the piece of the input is pure. -/
theorem compactInputSlotsOff
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {origI : ℕ → List (KeyPiece R)} {off : ℕ} {σ : DecoSel R AccTerm}
    (horigI : origI off = (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (inputPieces NT (termDeco NT listOne tsrc rail p) transportLabel p)).getD [])
    (hσ : (inputsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).lookup off = some σ)
    (hpure : ∀ q ∈ origI off, PiecePure (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail q)
    (lo : Letter → Fin R.letters) {G : Type} [Group G] (leaf : ℕ → G) :
    List.Forall₂ (SlotOff lo rail)
      (DecoSel.slots (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) (groupWordValue (cutReadsOf X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf)
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) (groupWordValue (cutReadsOf X NT T
          (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf)
          rail
          (compactInputs (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) origI off))
      (DecoSel.slots ((termDeco NT listOne tsrc rail p).prog p) (groupWordValue (cutReadsOf X NT T (termDeco NT listOne
        tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf)
        (σ.map (AccTerm.eval leaf (fun _ => 1)))) := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  set c := cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hc
  set pv := groupWordValue c.members.1 leaf with hpv
  have hroot : c.root < c.wp.length := root_cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP
  obtain ⟨v, hv, hvals, hlet, hvoff⟩ := cutSolution_facts X NT T carries tableSrc stripL hpos transportLabel coreOf
    chartL listOne tsrc rail p hB hC hE hF hRl hpr hseg hoff TP hss hrd leaf
  have hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true := fun e he hne => by
    rw [hlet e he]
    exact hstart e he hne
  have hW := hC.inputSlots leaf v hv off σ hσ pv
  set sgI := (((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off).bind
    (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one) with hsgI
  have hin : c.inputs.lookup off = some sgI := by
    show ((inputsOf X NT T Dd hpos transportLabel coreOf rail p).map fun t => (t.1, (((finalKt X NT T Dd hpos
      transportLabel coreOf rail p).2.2.1.lookup t.1).bind (inputSegOf NT Dd transportLabel rail p)).getD
        (.run 0 0 false false .one))).lookup off = _
    rw [lookup_map_key (fun k => (((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup k).bind
      (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one)), hσ]
    rfl
  have hsgc : sgI ∈ c.segs := List.mem_append_right _ (List.mem_map.mpr ⟨(off, sgI), mem_of_lookup _ off _ hin, rfl⟩)
  have hτI : ((compactInputs c.build (Dd.prog p).length).lookup off).getD (.lit []) =
      (c.segSel sgI).shiftRefs (Dd.prog p).length := by
    rw [lookup_compactInputs, lookup_build_inputs, hin]
    rfl
  have hfree : DecoSel.slots (compactProg c.build (Dd.prog p)) pv
      ((((compactInputs c.build (Dd.prog p).length).lookup off).getD (.lit [])).map pv) =
      segSlots leaf (c.vals leaf) sgI := by
    rw [hτI, DecoSel.map_shiftRefs, compactProg, slots_append_shiftRefs]
    exact c.slots_segSel hroot hsgc leaf
  rw [hW, mergedOracle]
  -- the degenerate input: no item, no piece, the empty run
  have hdeg : inputRead X NT T Dd hpos transportLabel coreOf rail p off = [] → origI off = [] →
      sgI = .run 0 0 false false .one →
      List.Forall₂ (SlotOff lo rail)
        (DecoSel.slots (compactProg c.build (Dd.prog p)) pv (mergeKey (compactProg c.build (Dd.prog p)) pv rail
          (((compactInputs c.build (Dd.prog p).length).lookup off).getD (.lit [])) (origI off)))
        ((inputRead X NT T Dd hpos transportLabel coreOf rail p off).flatMap (readSlot leaf v)) := by
    intro h1 h2 h3
    rw [h1, h2, mergeKey_of_railFree _ _ rail _ _ (fun _ h => absurd h List.not_mem_nil), hfree, h3]
    simp [segSlots]
  cases ho : (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off with
  | none =>
      refine hdeg (by simp [inputRead, ho]) (by rw [horigI, ho]; rfl) (by rw [hsgI, ho]; rfl)
  | some o =>
      cases o with
      | word vi k =>
          cases hvt : (vertexAt p vi).1 with
          | inl _ =>
              refine hdeg (by simp [inputRead, ho, hvt]) (by rw [horigI, ho]; simp [inputPieces, hvt])
                (by rw [hsgI, ho]; simp [inputSegOf, hvt])
          | inr r =>
              have hvi := lt_of_vertexAt_inr hvt
              have hlw := fun a ha => length_decoWordAt_owner X NT carries tableSrc stripL transportLabel coreOf
                chartL listOne tsrc rail p hB hvi hvt (a := a) ha
              have hP := passInputTriples NT Dd transportLabel rail p vi r (leaf := leaf) (vals := c.vals leaf)
                hRl.dual hrailv hvals hlet hF.addrs hvi hvt (hseg vi hvi r hvt) hlw r 0 (fun a ha => ha)
              rcases hP.lookup (fun a b c h => ⟨h.1, h.2.1⟩) k with ⟨h1, h2, h3⟩ |
                ⟨a, b, c', h1, h2, h3, -, -, hT, w, bb, s, e, f, hb, hfit⟩
              · refine hdeg (by simp [inputRead, ho, hvt, h1]) (by rw [horigI, ho]; simp [inputPieces, hvt, h2,
                numberPieces])
                  (by rw [hsgI, ho]; simp [inputSegOf, hvt, h3])
              · have hrd : inputRead X NT T Dd hpos transportLabel coreOf rail p off = a.2 := by
                  simp [inputRead, ho, hvt, h1]
                have hsg : sgI = c'.2 := by rw [hsgI, ho]; simp [inputSegOf, hvt, h3]
                have hoI : origI off = numberPieces 0 [b.2] := by rw [horigI, ho]; simp [inputPieces, hvt, h2]
                rw [hrd, hoI]
                rw [hoI] at hpure
                rw [hsg] at hfree hτI
                rw [hb] at hT hpure ⊢
                have hfitQ := decoWordAt_compactProg_of_fits c.build (Dd.prog p) (s := s) hfit
                obtain ⟨hlet', hflag, hrun, hnil, hfilt⟩ := hT
                dsimp only at hlet' hflag hrun hnil hfilt
                have hf : f = true := by
                  cases f
                  · exact absurd (hnil rfl) (List.cons_ne_nil _ _)
                  · rfl
                subst hf
                obtain ⟨st, len, rev, d, g, hS⟩ := hrun rfl
                rw [List.singleton_inj] at hS
                rw [hS] at hfree hτI hfilt
                by_cases hra : ([(.inr (w, bb, s, e, some 0) : KeyPiece R)]).any
                    (pieceHasRail (compactProg c.build (Dd.prog p)) rail) = true
                · simp only [numberPieces] at hra hpure ⊢
                  simp only [mergeKey, hra, ↓reduceIte, slots_catTerms, List.flatMap_map]
                  have h := forall₂_slotOff_pieces_id lo rail leaf v (c.vals leaf) (Dd.prog p)
                    (compactProg c.build (Dd.prog p)) pv (((compactInputs c.build (Dd.prog p).length).lookup
                      off).getD (.lit [])) hRl.dual hvoff [(a.2, .inr (w, bb, s, e, true), [.run st len rev d g])] 0
                    (fun t ht => by
                      rw [List.mem_singleton.mp ht]
                      exact ⟨⟨hlet', hflag, fun _ => ⟨_, _, _, _, _, rfl⟩, fun h => absurd h (by decide), hfilt⟩,
                        _, rfl⟩)
                    (fun t ht w' b' s' e' f' hq => by
                      rw [List.mem_singleton.mp ht] at hq
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at hq
                      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hq
                      exact hfitQ)
                    (by simpa [numberPieces] using hpure)
                    (fun k' sg hk' => by
                      have hk0 : k' = 0 ∧ sg = .run st len rev d g := by
                        rcases k' with _ | k'
                        · simp at hk'; exact ⟨rfl, hk'.symm⟩
                        · simp at hk'
                      obtain ⟨rfl, rfl⟩ := hk0
                      refine ⟨_, _, _, by rw [Nat.add_zero, hτI]; exact leafRef_ref_shift _ _ _ _, ?_⟩
                      rw [compactProg, show (.ref (runNode (c.runEntry (st, len)).1 (c.runEntry (st, len)).2.1 rev d +
                          (Dd.prog p).length) (pv (c.termAddr g)) (!rev) : DecoSel R G) =
                          (DecoSel.ref (runNode (c.runEntry (st, len)).1 (c.runEntry (st, len)).2.1 rev d)
                            (pv (c.termAddr g)) (!rev)).shiftRefs (Dd.prog p).length from rfl, slots_append_shiftRefs]
                      exact c.slots_segSel hroot (show ReadSeg.run st len rev d g ∈ c.segs by rw [← hS, ← hsg]; exact
                        hsgc) leaf)
                  simpa [numberPieces] using h
                · rw [Bool.not_eq_true] at hra
                  have hpq : pieceHasRail (compactProg c.build (Dd.prog p)) rail
                      (.inr (w, bb, s, e, some 0) : KeyPiece R) = false := by
                    have h' := hra
                    simp only [List.any_cons, List.any_nil, Bool.or_false] at h'
                    exact h'
                  rw [mergeKey_of_railFree _ _ rail _ _ (fun q hq => by
                    simp only [numberPieces, List.mem_singleton] at hq
                    rw [hq]
                    exact hpq), hfree]
                  have hoffI : ∀ u ∈ ((decoWordAt (compactProg c.build (Dd.prog p)) w bb).drop s).take (e - s),
                      rail u.1 = false := by
                    intro u hu
                    have h' := List.any_eq_false.mp hpq u hu
                    simpa using h'
                  have hletQ : (a.2.flatMap (readSlot leaf v)).map slotLetter =
                      (((decoWordAt (compactProg c.build (Dd.prog p)) w bb).drop s).take (e - s)).map
                        fun u => some u.1 := by
                    rw [hlet', stretchLetters, hfitQ]
                  have hIoff : (a.2.flatMap (readSlot leaf v)).filter (offRail rail) = a.2.flatMap (readSlot leaf v) :=
                    List.filter_eq_self.mpr (offRail_of_letters rail _ _ hletQ hoffI)
                  have hSoff : (segSlots leaf (c.vals leaf) (.run st len rev d g)).filter (offRail rail) =
                      segSlots leaf (c.vals leaf) (.run st len rev d g) :=
                    List.filter_eq_self.mpr (offRail_segSlots (R := R) hRl.dual leaf hvoff _)
                  rw [List.flatMap_singleton, hSoff, hIoff] at hfilt
                  rw [hfilt]
                  exact forall₂_slotOff_refl lo rail _
      | rotCup _ _ =>
          refine hdeg (by simp [inputRead, ho]) (by rw [horigI, ho]; rfl) (by rw [hsgI, ho]; rfl)
      | rotCap _ _ =>
          refine hdeg (by simp [inputRead, ho]) (by rw [horigI, ho]; rfl) (by rw [hsgI, ho]; rfl)
      | ribCap _ _ _ _ =>
          refine hdeg (by simp [inputRead, ho]) (by rw [horigI, ho]; rfl) (by rw [hsgI, ho]; rfl)

omit [Fintype H] in
include T in
/-- **At every input with a value the merged value has the slot data of the input of the instrumented elimination
off the rails and its datum letters on the rails** (Lemmas 14.22, 14.36 and 14.37) at the typed datum, when the piece of
the input is pure. -/
theorem mergedInputSlotDataOff
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {origI : ℕ → List (KeyPiece R)} {off : ℕ} {σ : DecoSel R AccTerm}
    (horigI : origI off = (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (inputPieces NT (termDeco NT listOne tsrc rail p) transportLabel p)).getD [])
    (hσ : (inputsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).lookup off = some σ)
    (hpure : ∀ q ∈ origI off, PiecePure (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail q)
    (lo : Letter → Fin R.letters) (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    List.Forall₂ (SameSlotOff hτ lo rail) (slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc
        rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf) (compactProg (cutReadsOf X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT
        listOne tsrc rail p).prog p)) (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p)
        hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
        (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
        tsrc p TP ss rd).members.1 leaf) rail (compactInputs (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length)
        origI off))
      (slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf) ((termDeco NT listOne tsrc rail p).prog p) (σ.map (AccTerm.eval leaf
        (fun _ => 1)))) := by
  have h := compactInputSlotsOff X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hB hC hE hF hRl hpr hseg hstart hoff TP hss hrd horigI hσ hpure lo leaf
  rw [mergedOracle] at h ⊢
  rw [slotDataM_eq_slots hτ _ _ _ (noDupRef_mergeKey _ _ rail _ _ (noDupRef_compactInputs _ _ off)),
    slotDataM_eq_slots hτ _ _ _ ((noDupRef_map_iff _ σ).mpr
      (noDupRef_inputsOf X NT T _ hpos transportLabel coreOf rail hσ))]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ hab => sameSlotOff_slotToDatum rail hτ lo hab

omit [Fintype H] in
include T in
/-- **At a key without an input value the merged value at the input reads only letters on the rails**: no compact
value, and at most one piece, pure. -/
theorem mergedInputs_rails_of_noValue
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    {origI : ℕ → List (KeyPiece R)} {off : ℕ}
    (horigI : origI off = (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (inputPieces NT (termDeco NT listOne tsrc rail p) transportLabel p)).getD [])
    (hnone : (inputsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).lookup off = none)
    (hpure : ∀ q ∈ origI off, PiecePure (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail q)
        (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    ∀ x ∈ slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
        rail listOne tsrc p TP ss rd).members.1 leaf) (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p)
        hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) (groupWordValue (cutReadsOf X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf) rail
        (compactInputs (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc
        p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) origI off), ∃ y, x = .inl y ∧ rail y.1.1 =
        true := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  set c := cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hc
  set pv := groupWordValue c.members.1 leaf with hpv
  have hin : c.inputs.lookup off = none := by
    show ((inputsOf X NT T Dd hpos transportLabel coreOf rail p).map fun t => (t.1, (((finalKt X NT T Dd hpos
      transportLabel coreOf rail p).2.2.1.lookup t.1).bind (inputSegOf NT Dd transportLabel rail p)).getD
        (.run 0 0 false false .one))).lookup off = _
    rw [lookup_map_key (fun k => (((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup k).bind
      (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one)), hnone]
    rfl
  have hτI : ((compactInputs c.build (Dd.prog p).length).lookup off).getD (.lit []) = .lit [] := by
    rw [lookup_compactInputs, lookup_build_inputs, hin]
    rfl
  have hshape : (origI off).length ≤ 1 ∧ ∀ π ∈ origI off, ∃ w b s e x, π = .inr (w, b, s, e, x) := by
    rw [horigI]
    cases (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off with
    | none => exact ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩
    | some o => exact inputPieces_le_one NT Dd transportLabel p o
  intro x hx
  rw [mergedOracle, hτI] at hx
  by_cases hra : (origI off).any (pieceHasRail (compactProg c.build (Dd.prog p)) rail) = true
  · simp only [mergeKey, hra, ↓reduceIte] at hx
    obtain ⟨π, hπ, hπr⟩ := List.any_eq_true.mp hra
    have hO : origI off = [π] := by
      rcases hO' : origI off with _ | ⟨π₀, rest⟩
      · rw [hO'] at hπ; exact absurd hπ List.not_mem_nil
      · have hl := hshape.1
        rw [hO'] at hl hπ
        have hr : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl; omega)
        subst hr
        rw [List.mem_singleton.mp hπ]
    obtain ⟨w, b, s, e, i, rfl⟩ := hshape.2 π hπ
    obtain ⟨fl, hfl⟩ := hpure _ hπ
    rw [hO] at hx
    obtain ⟨u₀, hu₀, hu₀r⟩ := List.any_eq_true.mp hπr
    have hne : ((decoWordAt (compactProg c.build (Dd.prog p)) w b).drop s).take (e - s) ≠ [] :=
      List.ne_nil_of_mem hu₀
    have hfl1 : fl = true := by rw [← hfl u₀ hu₀]; exact hu₀r
    subst hfl1
    simp only [List.map_cons, List.map_nil, catTerms] at hx
    rw [pieceTerm_of_pure _ pv rail _ hfl] at hx
    simp only [hne, ↓reduceIte, catTerms, slotDataM, blockTerm, List.map_nil, List.append_nil] at hx
    rw [slotDataM_eq_slots hτ _ _ _ (noDupRef_of_pathTerm _ (pathTerm_refSliceM _ pv _ _ _ _ _)), slots_refSliceM,
      Nat.add_sub_cancel_left] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have hz' : z ∈ (((decoWordAt (compactProg c.build (Dd.prog p)) w b).drop s).take (e - s)).map
        fun u => (.inr (u.1, u.2.1, 1 * (u.2.2.map pv).prod) : SlotItem R (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) := by
      rw [← stretch_map_slots]
      have e1 : ((DecoSel.slots (compactProg c.build (Dd.prog p)) pv (.ref w 1 b : DecoSel R _)).drop s).take
          (((decoWordAt (compactProg c.build (Dd.prog p)) w b).drop s).take (e - s)).length =
          (((decoWordAt (compactProg c.build (Dd.prog p)) w b).map fun u => (.inr (u.1, u.2.1,
            1 * (u.2.2.map pv).prod) : SlotItem R _)).drop s).take (e - s) := by
        show (((decoWordAt (compactProg c.build (Dd.prog p)) w b).map fun u => (.inr (u.1, u.2.1,
            1 * (u.2.2.map pv).prod) : SlotItem R _)).drop s).take _ = _
        rw [← List.map_drop, ← List.map_take, take_length_take, List.map_take]
      rw [← e1]
      exact hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz'
    exact ⟨_, rfl, hfl u hu⟩
  · rw [Bool.not_eq_true] at hra
    simp only [mergeKey, hra, Bool.false_eq_true, ↓reduceIte, DecoSel.map, slotDataM, List.map_nil] at hx
    exact absurd hx List.not_mem_nil

omit [Fintype H] in
include T in
/-- **The slots of the read items of the source word of an input put their letters at given lifts** when every
solution of the cut graph in `H` at the twists of the leaves puts the letter of every read item, with its start and its
member multiplied by the evaluated weight of the item, at the lift of its place. -/
theorem inputSlots_puts
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (st : ℕ × ℕ → H × Fin R.letters) (q : Fin RT.letters → Bool) (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    {off : ℕ} {σ : DecoSel R AccTerm}
    (hσ : (inputsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).lookup off = some σ)
    {v : CEnd → CutValG (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}
    (hv : PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf v) (lift
      : ℕ → H)
    (hputs : ∀ v' : CEnd → CutValG H, PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      listOne tsrc p
        (fun j => (leaf j).right) v' →
      ∀ (k : ℕ) (e : CEnd) (d : Bool) (g : AccTerm),
        (inputRead X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p off)[k]? = some (.letter
          e d g) →
        q (TL.lo (lift k) (X.letterOf (if d then dualLetter (v' e).1 else (v' e).1))) = false →
        PutsAtLift TL X.letterOf st (if d then dualLetter (v' e).1 else (v' e).1) (v' e).2.1
          (g.eval (fun j => (leaf j).right) (fun _ => 1) * (v' e).2.2) (lift k)) :
    ∀ (k : ℕ) (a : Letter) (s : ℕ × ℕ) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H),
      (((inputRead X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p off).flatMap (readSlot
        leaf v)).map
        (slotToDatum hτ))[k]? = some (.inl ((a, s), x)) → q (TL.lo (lift k) (X.letterOf a)) = false →
        PutsAtLift TL X.letterOf st a s x.right (lift k) := by
  intro k a s x hk hq
  rw [List.getElem?_map, getElem?_flatMap_readSlot] at hk
  cases hit : (inputRead X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p off)[k]? with
  | none => simp [hit] at hk
  | some it =>
      rw [hit] at hk
      cases it with
      | lit _ => simp [slotToDatum] at hk
      | letter e d g =>
          simp only [Option.map_some, slotToDatum, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at hk
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
          have h := hputs (mapVal SemidirectProduct.rightHom v)
            (pathSol_map X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc
              (SemidirectProduct.rightHom : RT.Perms ⋊[actHom hτ.act hτ.mul] H →* H) hv) k e d g hit hq
          have hφ := AccTerm.eval_monoidHom
            (SemidirectProduct.rightHom : RT.Perms ⋊[actHom hτ.act hτ.mul] H →* H) leaf (fun _ => 1) g
          simp only [map_one] at hφ
          simp only [mapVal, SemidirectProduct.rightHom_eq_right] at h hφ
          simp only [SemidirectProduct.mul_right, hφ]
          exact h

/-! ## At the program to which the pieces are moved -/

omit [Fintype H] in
/-- **The merged value of moved pieces has the slot data it had**, over the program with the standalone nodes after
it, at the typed datum. -/
theorem slotDataM_mergeKey_moved (S : SharedPositions R) (P₀ Pc : DecoProgram) (ψ : ℕ → ℕ)
    (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (tbl : List (ℕ × DecoSel R ℕ)) (off : ℕ)
    (hnd : ∀ n, NoDupRef (compactAt tbl n off)) {pieces : List (KeyPiece R)} (hmv : MovedFits P₀ Pc ψ pieces) :
    slotDataM hτ pv (compactProg S Pc) (mergeKey (compactProg S Pc) pv rail (compactAt tbl Pc.length off)
        (pieces.map (movePiece ψ))) =
      slotDataM hτ pv (compactProg S P₀) (mergeKey (compactProg S P₀) pv rail (compactAt tbl P₀.length off) pieces) :=
        by
  rw [slotDataM_eq_slots hτ _ _ _ (noDupRef_mergeKey _ _ rail _ _ (hnd _)),
    slotDataM_eq_slots hτ _ _ _ (noDupRef_mergeKey _ _ rail _ _ (hnd _)), slots_mergeKey_moved S P₀ Pc ψ pv rail tbl off
        hmv]

/-- The compact turns at an offset, read with default, are the compact entry there. -/
theorem compactTurns_getD (S : SharedPositions R) (n off : ℕ) :
    ((compactTurns S n).lookup off).getD (.lit []) = compactAt S.turns n off := by
  rw [lookup_compactTurns]
  rfl

/-- The compact inputs at an offset, read with default, are the compact entry there. -/
theorem compactInputs_getD (S : SharedPositions R) (n off : ℕ) :
    ((compactInputs S n).lookup off).getD (.lit []) = compactAt S.inputs n off := by
  rw [lookup_compactInputs]
  rfl

omit [Fintype H] in
include T in
/-- **The merged value of every rail key has the slot data of the value of the instrumented elimination off the
rails and its datum letters on the rails, the pieces moved to a program with the same words**
(Lemmas 14.22, 14.36 and 14.37) at the typed datum, when the pieces of the keys are pure: the slot
comparison of the merged values of
the route with sharing at its rail keys, over the program the pieces are moved to. -/
theorem mergedSlotsOff_moved
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {Pc : DecoProgram} {ψ : ℕ → ℕ} {origT : ℕ → List (KeyPiece R)}
    (horigT : ∀ off, origT off = ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p)).getD []).map (movePiece ψ))
    (hmv : ∀ off, MovedFits ((termDeco NT listOne tsrc rail p).prog p) Pc ψ ((((finalKt X NT T (termDeco NT listOne tsrc
        rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc
        rail p) hpos transportLabel coreOf rail p)).getD []))
    (hpureT : ∀ off, ∀ q ∈ origT off, PiecePure (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc) rail q)
    (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (off : ℕ)
    (hra : (origT off).any (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc) rail) = true) :
    List.Forall₂ (SameSlotOff hτ X.letterOf rail)
      (slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf) (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc) (mergedOracle (compactProg (cutReadsOf X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc)
        (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
        tsrc p TP ss rd).members.1 leaf) rail (compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc.length) origT off))
      (slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf) ((termDeco NT listOne tsrc rail p).prog p) ((((decoFinalW X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).getD (.lit [])).map
        (AccTerm.eval leaf (fun _ => 1)))) := by
  have hpure0 : ∀ off, ∀ q ∈ (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p)).getD [],
      PiecePure (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail q := fun off q hq =>
    (piecePure_moved _ _ _ ψ rail (hmv off) q hq).mp (hpureT off _ (by rw [horigT]; exact List.mem_map_of_mem hq))
  have hra0 : ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
      off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD []).any
      (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) =
      true := by
    rw [horigT, List.any_map] at hra
    rw [← hra]
    exact (any_congr_mem fun q hq => pieceHasRail_moved _ _ _ ψ rail (hmv off) q hq).symm
  have h := mergedSlotsOff_cut X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hτ
    hB hC hE hF hRl hpr hseg hstart hoff hkeys TP hss hrd (origT := fun off => (((finalKt X NT T (termDeco NT listOne
        tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map
      (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD []) (fun _ => rfl)
        hpure0 leaf off hra0
  rw [mergedOracle, horigT, compactTurns_getD, slotDataM_mergeKey_moved rail hτ _ _ _ ψ _ _ off
    (fun n => by rw [← compactTurns_getD]; exact noDupRef_compactTurns _ _ off) (hmv off), ← compactTurns_getD]
  exact h

include T in
/-- **The data of the merged values at the inputs off a set of letters containing the rails are typed, the pieces
moved to a program with the same words** (Lemmas 14.22, 14.36 and 14.37); Lemma 14.37, as `mergedInputsTyped`. -/
theorem mergedInputsTyped_moved
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {Pc : DecoProgram} {ψ : ℕ → ℕ} {origI : ℕ → List (KeyPiece R)}
    (horigI : ∀ off, origI off = ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p).2.2.1.lookup off).map (inputPieces NT (termDeco NT listOne tsrc rail p) transportLabel p)).getD []).map
        (movePiece ψ))
    (hmvI : ∀ off, MovedFits ((termDeco NT listOne tsrc rail p).prog p) Pc ψ ((((finalKt X NT T (termDeco NT listOne
        tsrc
        rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map (inputPieces NT (termDeco NT listOne tsrc rail
        p) transportLabel p)).getD []))
    (hpure : ∀ off, ∀ q ∈ origI off, PiecePure (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc) rail q)
    {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters} (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hmate : ∀ x, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (X.letterOf x) * l) = dualLetter (tl x l)) (q : Fin RT.letters → Bool)
    (hrs : ∀ (m : H) (x : Letter), rail x = true → q (TL.lo m (X.letterOf x)) = true)
    (st : ℕ × ℕ → H × Fin R.letters) (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (ls : ℕ → List H)
    (hputs : ∀ off σ, (inputsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).lookup off
      = some σ →
      ∀ v : CEnd → CutValG H, PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
        tsrc p
        (fun j => (leaf j).right) v →
      ∀ (k : ℕ) (e : CEnd) (d : Bool) (g : AccTerm),
        (inputRead X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p off)[k]? = some (.letter
          e d g) →
        q (TL.lo ((usedLifts TL X.letterOf (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
          transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc) (mergedOracle (compactProg (cutReadsOf X NT T
          (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc)
          (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
          tsrc p TP ss rd).members.1 leaf) rail (compactInputs (cutReadsOf X NT T (termDeco NT listOne tsrc rail p)
          hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc.length) origI off) (ls off)).getD k 1)
          (X.letterOf (if d then dualLetter (v e).1 else (v e).1))) = false →
        PutsAtLift TL X.letterOf st (if d then dualLetter (v e).1 else (v e).1) (v e).2.1
          (g.eval (fun j => (leaf j).right) (fun _ => 1) * (v e).2.2)
          ((usedLifts TL X.letterOf (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc) (mergedOracle (compactProg (cutReadsOf X NT T
            (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc)
            (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
            listOne tsrc p TP ss rd).members.1 leaf) rail (compactInputs (cutReadsOf X NT T (termDeco NT listOne tsrc
            rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc.length) origI off) (ls off)).getD
            k 1)) :
    ∀ off, ∀ d ∈ selDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
        coreOf rail listOne tsrc p TP ss rd).members.1 leaf) X.letterOf tl (compactProg (cutReadsOf X NT T (termDeco NT
        listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc)
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).build Pc) (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
          transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf) rail (compactInputs (cutReadsOf X NT T
          (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc.length)
          origI off) (ls off),
      q (d.letter loT) = false → DatumTyped TL (fun y => y.right) st loT d := by
  intro off
  have hpure0 : ∀ q ∈ (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (inputPieces NT (termDeco NT listOne tsrc rail p) transportLabel p)).getD [],
      PiecePure (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail q := fun q hq =>
    (piecePure_moved _ _ _ ψ rail (hmvI off) q hq).mp (hpure off _ (by rw [horigI]; exact List.mem_map_of_mem hq))
  have heq : slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
      coreOf rail listOne tsrc p TP ss rd).members.1 leaf) (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc
      rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc) (mergedOracle (compactProg (cutReadsOf
      X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc)
      (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc
      p TP ss rd).members.1 leaf) rail (compactInputs (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
      transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc.length) origI off) =
      slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf) (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) (groupWordValue (cutReadsOf X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).members.1 leaf) rail
        (compactInputs (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc
          p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) (fun off => (((finalKt X NT T (termDeco
          NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map (inputPieces NT (termDeco NT
          listOne tsrc rail p) transportLabel p)).getD []) off) := by
    rw [mergedOracle, mergedOracle, horigI, compactInputs_getD, compactInputs_getD,
      slotDataM_mergeKey_moved rail hτ _ _ _ ψ _ _ off
        (fun n => by rw [← compactInputs_getD]; exact noDupRef_compactInputs _ _ off) (hmvI off)]
  cases hσ : (inputsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).lookup off with
  | none =>
      intro d hd hq
      have hrails := mergedInputs_rails_of_noValue X NT T hpos transportLabel coreOf listOne tsrc rail p hτ TP
        (origI := fun off => (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          p).2.2.1.lookup off).map (inputPieces NT (termDeco NT listOne tsrc rail p) transportLabel p)).getD []) rfl hσ
          hpure0 leaf
      rw [← heq] at hrails
      have h := letter_mem_of_slots_rails hτ _ X.letterOf hlo hmate hdual _ rail q hrs _ (ls off) hrails d hd
      rw [hq] at h
      cases h
  | some σ =>
      intro d hd hqd
      obtain ⟨v, hv⟩ := hC.sol leaf
      have hs := mergedInputSlotDataOff X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc
        rail p hτ hB hC hE hF hRl hpr hseg hstart hoff TP hss hrd
        (origI := fun off => (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          p).2.2.1.lookup off).map (inputPieces NT (termDeco NT listOne tsrc rail p) transportLabel p)).getD []) rfl hσ
          hpure0 X.letterOf leaf
      rw [← heq, slotDataM_eq_slots hτ _ _ _ ((noDupRef_map_iff _ σ).mpr
        (noDupRef_inputsOf X NT T _ hpos transportLabel coreOf rail hσ)), hC.inputSlots leaf v hv off σ hσ _] at hs
      exact datumTyped_of_slotsOff_lifts hτ _ X.letterOf st hpos hlo hmate hdual _ _ (ls off) rail q hrs _ hs
        (inputSlots_puts X NT T hpos transportLabel coreOf listOne tsrc rail p hτ hC st q leaf hσ hv _
          (hputs off σ hσ)) d hd hqd

omit [Fintype H] in
include T in
/-- **At a key whose pieces carry no rail the merged value has the slot data of the value of the instrumented
elimination, the pieces moved to a program with the same words** (Lemmas 14.22, 14.23 and 14.37), as
`mergedSlotData_railFree`. -/
theorem mergedSlotData_railFree_moved
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {Pc : DecoProgram} {ψ : ℕ → ℕ} {origT : ℕ → List (KeyPiece R)} {off : ℕ} {σ : DecoSel R AccTerm}
    (horig : origT off = ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p)).getD []).map (movePiece ψ))
    (hmv : MovedFits ((termDeco NT listOne tsrc rail p).prog p) Pc ψ ((((finalKt X NT T (termDeco NT listOne tsrc rail
        p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc rail p)
        hpos transportLabel coreOf rail p)).getD []))
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
        some σ)
    (hrf : (origT off).any (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc) rail) = false) (leaf : ℕ → RT.Perms ⋊[actHom
        hτ.act hτ.mul] H) :
    slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf) (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc) (mergedOracle (compactProg (cutReadsOf X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc)
        (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
        tsrc p TP ss rd).members.1 leaf) rail (compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build Pc.length) origT off) =
      slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).members.1 leaf) ((termDeco NT listOne tsrc rail p).prog p) (σ.map (AccTerm.eval leaf
        (fun _ => 1))) := by
  have hrf0 : ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
      off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD []).any
      (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) =
      false := by
    rw [horig, List.any_map] at hrf
    rw [← hrf]
    exact (any_congr_mem fun q hq => pieceHasRail_moved _ _ _ ψ rail hmv q hq).symm
  rw [mergedOracle, horig, compactTurns_getD, slotDataM_mergeKey_moved rail hτ _ _ _ ψ _ _ off
    (fun n => by rw [← compactTurns_getD]; exact noDupRef_compactTurns _ _ off) hmv, ← compactTurns_getD]
  exact mergedSlotData_railFree X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hτ
    hB hC hE hF hRl hpr hseg hstart hoff hkeys TP hss hrd (origT := fun off => (((finalKt X NT T (termDeco NT listOne
        tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off).map
      (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD []) rfl hσ hrf0 leaf

end KeyRoute

end CutGraph

end SymPlGH.Record.Direct
