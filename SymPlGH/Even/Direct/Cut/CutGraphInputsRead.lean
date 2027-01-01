module

public import SymPlGH.Even.Direct.Cut.CutGraphTurnsRead

/-!
# Every input of a transport reads its source letters

See Lemma 14.34.

The inputs of the transports of a recipe sit at word nodes of the recipe, one input per word node
(`passInputs_keys`, `passInputs_nodup`), and by induction on the recipe every input selects the source letters of its
transport off the values (`inputsRead`): the members arriving at a transport are the values of its source ends.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Keys

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (transportLabel : ℕ)

/-- The key of every input of a pass is at least `offW` and below `offW` plus the word count of the
    compiled recipe. -/
theorem passInputs_keys : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    ∀ e ∈ passInputs (R := R) NT ws ra cutsAt segs cw cv transportLabel r offW offV ms,
      offW ≤ e.1 ∧ e.1 < offW + wordCount (recipeC NT ws ra cutsAt r)
  | .coupon l s t, offW, offV, ms, e, he => by
      simp only [passInputs] at he
      split_ifs at he with h
      · simp only [List.mem_singleton] at he
        subst he
        have hn := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
        have hw : wordCount (recipeC NT ws ra cutsAt (.coupon l s t)) =
            inWords NT ws l (ra s) (ra t) + wordCount (tableExpr NT ws l (ra s) (ra t)) :=
          wordCount_couponExpr_listOne h.1
        dsimp only
        omega
      · simp at he
  | .identity _, _, _, _, e, he => by simp [passInputs] at he
  | .cup _, _, _, _, e, he => by simp [passInputs] at he
  | .cap _, _, _, _, e, he => by simp [passInputs] at he
  | .comp f g, offW, offV, ms, e, he => by
      simp only [passInputs, List.mem_append] at he
      have wc : wordCount (recipeC NT ws ra cutsAt (.comp f g)) =
          wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
      rw [wc]
      rcases he with he | he
      · have := passInputs_keys f offW offV ms e he; omega
      · have := passInputs_keys g _ _ _ e he; omega
  | .tensor f g, offW, offV, ms, e, he => by
      simp only [passInputs, List.mem_append] at he
      have wc : wordCount (recipeC NT ws ra cutsAt (.tensor f g)) =
          wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
      rw [wc]
      rcases he with he | he
      · have := passInputs_keys f offW offV _ e he; omega
      · have := passInputs_keys g _ _ _ e he; omega

/-- The inputs of a pass have distinct keys. -/
theorem passInputs_nodup : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    ((passInputs (R := R) NT ws ra cutsAt segs cw cv transportLabel r offW offV ms).map Prod.fst).Nodup
  | .coupon l s t, offW, offV, ms => by
      simp only [passInputs]
      split_ifs <;> simp
  | .identity _, _, _, _ => by simp [passInputs]
  | .cup _, _, _, _ => by simp [passInputs]
  | .cap _, _, _, _ => by simp [passInputs]
  | .comp f g, offW, offV, ms => by
      simp only [passInputs, List.map_append]
      refine List.nodup_append.mpr ⟨passInputs_nodup f _ _ _, passInputs_nodup g _ _ _, fun a ha b hb hab => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
      have h1 := passInputs_keys NT ws ra cutsAt segs cw cv transportLabel f offW offV ms e he
      have h2 := passInputs_keys NT ws ra cutsAt segs cw cv transportLabel g _ _ _ e' he'
      omega
  | .tensor f g, offW, offV, ms => by
      simp only [passInputs, List.map_append]
      refine List.nodup_append.mpr ⟨passInputs_nodup f _ _ _, passInputs_nodup g _ _ _, fun a ha b hb hab => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
      have h1 := passInputs_keys NT ws ra cutsAt segs cw cv transportLabel f offW offV _ e he
      have h2 := passInputs_keys NT ws ra cutsAt segs cw cv transportLabel g _ _ _ e' he'
      omega

end Keys

section Inputs

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (transportLabel : ℕ)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G) (w : CEnd → CutValG G)
  (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm) (val : (ℕ × ℕ) × Bool → AccTerm)
  (leaf' fr' : ℕ → G) (addrs : List ℕ)

/-- **The inputs of the transports of a recipe select the source letters of the transports** (Lemma 14.34), key by key:
the members arriving at a transport are the values of its source ends. -/
theorem inputsRead (hW : WordVals Dd p w val leaf' fr' addrs) :
    ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), r.Typed p.1.1 →
      (∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length) →
      CreatorsAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv r offW offV →
      FlowLaws NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem p.1.1 val r offV →
      FlowIn NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 val r offV ms →
      (∀ a ∈ r.addresses, a ∈ addrs) →
      List.Forall₂ (TurnRead Dd p leaf w leaf' fr')
        (passInputs NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv transportLabel r offW offV ms)
        (passInputReads NT Dd transportLabel p r offW)
  | .coupon l s t, offW, offV, ms, _, hlen, _, _, hin, ha => by
      simp only [passInputs, passInputReads]
      split_ifs with h
      · refine .cons ⟨rfl, fun dv => ?_⟩ .nil
        have hsa : s ∈ addrs := ha s (by simp [Expr.addresses])
        have hn : (Dd.segsAt p (Dd.raOf p s)).length = (p.1.1.word s).length := hlen s (by simp [Expr.addresses])
        obtain ⟨hml, hmv⟩ := hin
        have hml' : ms.length = (Dd.segsAt p (Dd.raOf p s)).length := by
          simp [Expr.srcPos, Expr.length_posWord] at hml
          omega
        exact slots_segSel_word (R := R) (Dd.prog p) dv leaf w (AccTerm.eval leaf' fr') s false hml'.symm
          (fun j h' => hW.letters s hsa j h' false)
          (fun j h' => by
            have := hmv j (by simp [Expr.srcPos, Expr.length_posWord]; omega) _ leaf' fr'
            rw [List.getD_eq_getElem _ _ h'] at this
            rw [this]
            have hs : (Expr.srcEnds p.1.1 (.coupon l s t)).getD j ((0, 0), false) = ((s, j), false) := by
              simp [Expr.srcEnds, Expr.srcPos, Expr.posWord, show j < (p.1.1.word s).length by omega]
            rw [hs]
            simp only [srcMult, AccTerm.eval, inv_one, one_mul]
            exact hW.vals s hsa j (by omega) false)
      · exact .nil
  | .identity _, _, _, _, _, _, _, _, _, _ => by simp only [passInputs, passInputReads]; exact .nil
  | .cup _, _, _, _, _, _, _, _, _, _ => by simp only [passInputs, passInputReads]; exact .nil
  | .cap _, _, _, _, _, _, _, _, _, _ => by simp only [passInputs, passInputReads]; exact .nil
  | .comp f g, offW, offV, ms, hTy, hlen, hC, hF, hin, ha => by
      obtain ⟨hinf, hing⟩ := flowIn_comp NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv p.1.1 val
        hTy hlen hC hF hin
      obtain ⟨hTf, hTg, -⟩ := hTy
      obtain ⟨hFf, hFg, -⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      simp only [passInputs, passInputReads]
      exact List.rel_append
        (inputsRead hW f offW offV ms hTf (fun a h => hlen a (List.mem_append_left _ h)) hCf hFf hinf
          (fun a h => ha a (List.mem_append_left _ h)))
        (inputsRead hW g _ _ _ hTg (fun a h => hlen a (List.mem_append_right _ h)) hCg hFg hing
          (fun a h => ha a (List.mem_append_right _ h)))
  | .tensor f g, offW, offV, ms, hTy, hlen, hC, hF, hin, ha => by
      obtain ⟨hinf, hing⟩ := flowIn_tensor NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 val
        hlen hin
      obtain ⟨hTf, hTg⟩ := hTy
      obtain ⟨hFf, hFg⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      simp only [passInputs, passInputReads]
      exact List.rel_append
        (inputsRead hW f offW offV _ hTf (fun a h => hlen a (List.mem_append_left _ h)) hCf hFf hinf
          (fun a h => ha a (List.mem_append_left _ h)))
        (inputsRead hW g _ _ _ hTg (fun a h => hlen a (List.mem_append_right _ h)) hCg hFg hing
          (fun a h => ha a (List.mem_append_right _ h)))

end Inputs

end CutGraph

end SymPlGH.Record.Direct
