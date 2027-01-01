module

public import SymPlGH.Even.Direct.RecipeEndLinks
public import SymPlGH.Even.Direct.RecipeLettersCut
public import SymPlGH.Even.Direct.OwnerCuts

/-!
# The turn slots of an owner recipe at the ends of its letters

Lemma 14.34 (the position of a strand at a piece is its variable carried
along the strand), Lemmas 14.34 and 14.37.

Every turn slot of a compiled owner recipe lies on the strand of a letter of the recipe (`turn_endOrig`): a slot of a
read cup is the origin of an end of a letter of the cup; a slot of a compiled cap is linked to an input letter of the
cap, the slot of the dual of a cut letter through the diagonal of the cap; a slot of a table is joined, through turn
slots and text variables, to the origin of an output letter of the table or to a text variable (`TableTurnsAt`). The
links lift along the context of the atom, at one letter per segment.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

section Turns

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (ws0 : WordProgram) (P : DecoProgram) (S : ℕ × ℕ → Prop)

/-- **The turn slots of a coupon lie on the strands of its output letters or are read by the text**: at every offset,
every turn slot of the compiled coupon is joined through turn slots and text variables to the origin of an output
letter of `S`, or to a text variable. -/
def TableTurnsAt (c : ℕ × ℕ × ℕ) : Prop :=
  ∀ vb tb, ∀ i < nTurns X ws letterCup (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)),
    (∃ j < (ws0.word c.2.2).length, S (c.2.2, j) ∧ ∃ k < letLen ws ra segs (c.2.2, j),
      EndPath ws X letterCup carries tabOrig tabSteps [] (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb
        (.turn (tb + i)) (endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon c.1 c.2.1 c.2.2) vb tb
          ((c.2.2, j), false) k)) ∨
    ∃ v, EndPath ws X letterCup carries tabOrig tabSteps [] (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb
      (.turn (tb + i)) (.var v)

/-- The cups of a recipe. -/
def Expr.cupAddrs : Recipe → List ℕ
  | .cup w => [w]
  | .comp f g => Expr.cupAddrs f ++ Expr.cupAddrs g
  | .tensor f g => Expr.cupAddrs f ++ Expr.cupAddrs g
  | _ => []

/-- The cups of a recipe are addresses of it. -/
theorem Expr.cupAddrs_sub : ∀ (r : Recipe), ∀ w ∈ Expr.cupAddrs r, w ∈ r.addresses
  | .cup w, w', h => by simpa [Expr.cupAddrs, Expr.addresses] using h
  | .comp f g, w, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (Expr.cupAddrs_sub f w h)
      · exact List.mem_append_right _ (Expr.cupAddrs_sub g w h)
  | .tensor f g, w, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (Expr.cupAddrs_sub f w h)
      · exact List.mem_append_right _ (Expr.cupAddrs_sub g w h)
  | .coupon _ _ _, _, h => by simp [Expr.cupAddrs] at h
  | .identity _, _, h => by simp [Expr.cupAddrs] at h
  | .cap _, _, h => by simp [Expr.cupAddrs] at h

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **Every turn slot of a compiled recipe lies on the strand of one of its letters** (Lemma 14.34), lifted along a
context, or is read by the text: at one letter per segment and as many compiled letters as letters at each address,
the letters of its cups and of its read caps in `S`, the turn slots of its coupons on their output letters of `S` or
read by the text, and the context keeping the origins of the ends of the letters of `S` off the outputs of the
occurrences. -/
theorem turn_endOrig :
    ∀ (r : Recipe) (vb tb : ℕ) (Φ : PosSrc → PosSrc) (Lk : List (PosSrc × PosSrc)), r.addresses.Nodup →
      WordsOK NT ws ra cutsAt segs P X carries r →
      (∀ x ∈ Expr.positions ws0 r, letPos ws ra segs x = x.2 ∧ letLen ws ra segs x = 1) →
      (∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length) →
      PosCtx Φ → LinksLift X ws letterCup carries tabOrig tabSteps [] Φ (recipeC NT ws ra cutsAt r) vb tb Lk →
      (∀ c ∈ recipeTriples r, TableTurnsAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps ws0 S c) →
      (∀ w ∈ Expr.cupAddrs r, ∀ j < (ws0.word w).length, S (w, j)) →
      (∀ w ∈ Expr.capAddrs r, nTurns X ws letterCup (.cap (ra w, false)) = 0 ∨
        (nTurns X ws letterCup (.cap (ra w, false)) = (ws.word (ra w)).length + (ws.word (ra w)).length ∧
          ∀ j < (ws0.word w).length, S (w, j))) →
      (∀ e : (ℕ × ℕ) × Bool, ∀ k, e.1 ∈ Expr.positions ws0 r → S e.1 → k < letLen ws ra segs e.1 →
        Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb e k) ≠ .occOut) →
      ∀ i < nTurns X ws letterCup (recipeC NT ws ra cutsAt r),
        (∃ e : (ℕ × ℕ) × Bool, ∃ k, e.1 ∈ Expr.positions ws0 r ∧ S e.1 ∧ k < letLen ws ra segs e.1 ∧
          Relation.EqvGen (fun p q => (p, q) ∈ Lk) (.turn (tb + i))
            (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb e k))) ∨
        ∃ v, Relation.EqvGen (fun p q => (p, q) ∈ Lk) (.turn (tb + i)) (.var v)
  | .coupon l s t, vb, tb, Φ, Lk, hnd, _, _, _, hΦ, hL, hT, _, _, hne, i, hi => by
      have hst : s ≠ t := by simpa [Expr.addresses] using hnd
      rcases hT (l, s, t) (by simp [recipeTriples]) vb tb i hi with ⟨j, hj, hS, k, hk, hp⟩ | ⟨v, hp⟩
      · have hpos : (t, j) ∈ Expr.positions ws0 (.coupon l s t) := by
          simp [Expr.positions, Expr.addresses, Expr.mem_posWord, hj]
        left
        refine ⟨((t, j), false), k, hpos, hS, hk, ?_⟩
        have h := EndPath.lift ws X letterCup carries tabOrig tabSteps [] hΦ hL
          (by rw [hΦ.turn]; exact PosSrc.noConfusion) (hne _ k hpos hS hk) hp
        rwa [hΦ.turn] at h
      · right
        refine ⟨v, ?_⟩
        have h := EndPath.lift ws X letterCup carries tabOrig tabSteps [] hΦ hL
          (by rw [hΦ.turn]; exact PosSrc.noConfusion) (by rw [hΦ.var]; exact PosSrc.noConfusion) hp
        rwa [hΦ.turn, hΦ.var] at h
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, hi => by
      exact absurd hi (by rw [show recipeC NT ws ra cutsAt (Expr.identity _) = .identity (ra _, false) from rfl,
        nTurns_identity]; omega)
  | .cup w, vb, tb, Φ, Lk, _, _, hone, hwl, hΦ, _, _, hcup, _, hne, i, hi => by
      left
      have hN : (ws.word (ra w)).length = (ws0.word w).length := hwl w (by simp [Expr.addresses])
      have hT : nTurns X ws letterCup (recipeC NT ws ra cutsAt (.cup w)) =
          (ws.word (ra w)).length + (ws.word (ra w)).length := by
        show nTurns X ws letterCup (.cup (ra w, false)) = _
        rw [nTurns_cup]
        rfl
      rw [hT] at hi
      have hS : ∀ j < (ws0.word w).length, S (w, j) := hcup w (by simp [Expr.cupAddrs])
      have hpos : ∀ j < (ws0.word w).length, (w, j) ∈ Expr.positions ws0 (.cup w) := fun j hj => by
        simp [Expr.positions, Expr.addresses, Expr.mem_posWord, hj]
      by_cases hiN : i < (ws.word (ra w)).length
      · have hj : i < (ws0.word w).length := hN ▸ hiN
        obtain ⟨hp1, hl1⟩ := hone (w, i) (hpos i hj)
        refine ⟨((w, i), true), 0, hpos i hj, hS i hj, by rw [hl1]; omega, ?_⟩
        simp only [endOrig, ↓reduceIte, hp1, Nat.add_zero, hΦ.turn]
        exact .refl _
      · have hj : (ws.word (ra w)).length + (ws.word (ra w)).length - 1 - i < (ws0.word w).length := by omega
        obtain ⟨hp1, hl1⟩ := hone _ (hpos _ hj)
        refine ⟨((w, (ws.word (ra w)).length + (ws.word (ra w)).length - 1 - i), false), 0, hpos _ hj, hS _ hj,
          by rw [hl1]; omega, ?_⟩
        simp only [endOrig, Bool.false_eq_true, ↓reduceIte, hp1, Nat.add_zero, hΦ.turn]
        rw [show (ws.word (ra w)).length + (ws.word (ra w)).length - 1 -
          ((ws.word (ra w)).length + (ws.word (ra w)).length - 1 - i) = i by omega]
        exact .refl _
  | .cap w, vb, tb, Φ, Lk, _, hW, hone, hwl, hΦ, hL, _, _, hcap, hne, i, hi => by
      have hN : (ws.word (ra w)).length = (ws0.word w).length := hwl w (by simp [Expr.addresses])
      have hcT : nTurns X ws letterCup (recipeC NT ws ra cutsAt (.cap w)) =
          nTurns X ws letterCup (.cap (ra w, false)) :=
        nTurns_cutCap X ws letterCup (readLetterAt NT ws) (ra w) _
      rw [hcT] at hi
      rcases hcap w (by simp [Expr.capAddrs]) with h0 | ⟨h2, hS⟩
      · omega
      rw [h2] at hi
      left
      have hA : ¬ turnCoords X letterCup ws (.cap (ra w, false)) = [] := by
        intro h
        simp [nTurns, wordCoords, h] at h2
        omega
      have hpos : ∀ j < (ws0.word w).length, (w, j) ∈ Expr.positions ws0 (.cap w) := fun j hj => by
        simp [Expr.positions, Expr.addresses, Expr.mem_posWord, hj]
      have hts : ∀ t ∈ (cutsAt w).map Prod.snd, ∃ x, ws.word t.2.1 = [x] ∧
          ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word (ra w) := by
        intro t ht
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
        exact cutPieces_of_wordsOK NT ws ra cutsAt segs P X carries hws hW c hc
      set N := (ws.word (ra w)).length with hNdef
      -- the input letter of the cap at a place below `2N` is the origin of an end of a letter of the cap
      have hinp : ∀ m < N + N, ∃ e : (ℕ × ℕ) × Bool, e.1 ∈ Expr.positions ws0 (.cap w) ∧ S e.1 ∧
          letLen ws ra segs e.1 = 1 ∧
          endOrig NT ws ra cutsAt segs X letterCup tabOrig (.cap w) vb tb e 0 = .inp m := by
        intro m hm
        by_cases hmN : m < N
        · have hj : N - 1 - m < (ws0.word w).length := by omega
          obtain ⟨hp1, hl1⟩ := hone _ (hpos _ hj)
          refine ⟨((w, N - 1 - m), true), hpos _ hj, hS _ hj, hl1, ?_⟩
          simp only [endOrig, ↓reduceIte, hp1, Nat.add_zero]
          congr 1
          simp only at hp1 ⊢
          omega
        · have hj : m - N < (ws0.word w).length := by omega
          obtain ⟨hp1, hl1⟩ := hone _ (hpos _ hj)
          refine ⟨((w, m - N), false), hpos _ hj, hS _ hj, hl1, ?_⟩
          simp only [endOrig, Bool.false_eq_true, ↓reduceIte, hp1, Nat.add_zero]
          congr 1
          simp only at hp1 ⊢
          omega
      have hcapC : recipeC NT ws ra cutsAt (.cap w) =
          cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd) := rfl
      have hstep : ∀ m < N + N, (∀ t ∈ (cutsAt w).map Prod.snd, m ≠ N + (ws.word t.1).length) →
          ∃ e : (ℕ × ℕ) × Bool, e.1 ∈ Expr.positions ws0 (.cap w) ∧ S e.1 ∧ 0 < letLen ws ra segs e.1 ∧
            Relation.EqvGen (fun p q => (p, q) ∈ Lk) (.turn (tb + m))
              (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig (.cap w) vb tb e 0)) := by
        intro m hm hnc
        obtain ⟨e, he, hSe, hle, horig⟩ := hinp m hm
        have hl := cutCap_link_cap X ws letterCup carries tabOrig tabSteps [] (readLetterAt NT ws) (ra w) hA
          ((cutsAt w).map Prod.snd) vb tb hts m hm hnc
        rw [← hcapC] at hl
        refine ⟨e, he, hSe, by omega, ?_⟩
        have h := hL.rel hl (by rw [hΦ.turn]; exact PosSrc.noConfusion)
          (by rw [← horig]; exact hne e 0 he hSe (by omega))
        rwa [hΦ.turn, ← horig] at h
      by_cases hc : ∃ t ∈ (cutsAt w).map Prod.snd, i = N + (ws.word t.1).length
      · -- the slot of the dual of a cut letter: through the diagonal of the cap to the slot of the letter
        obtain ⟨t, ht, rfl⟩ := hc
        obtain ⟨x, hx, hW'⟩ := hts t ht
        have hlenW := congrArg List.length hW'
        simp only [List.length_append, List.length_cons, List.length_nil] at hlenW
        set i' := N - 1 - (ws.word t.1).length with hi'
        have hi'N : i' < N := by omega
        have hdiag := cutCap_link_diag X ws letterCup carries tabOrig tabSteps [] (readLetterAt NT ws) (ra w) hA
          ((cutsAt w).map Prod.snd) vb tb i' hi'N (by simp)
        rw [← hcapC, show N + N - 1 - i' = N + (ws.word t.1).length by omega] at hdiag
        obtain ⟨e, he, hSe, hle, hrel⟩ := hstep i' (by omega) (fun t' _ => by omega)
        refine ⟨e, 0, he, hSe, hle, .trans _ _ _ ?_ hrel⟩
        have h := hL.rel hdiag (by rw [hΦ.turn]; exact PosSrc.noConfusion) (by rw [hΦ.turn]; exact PosSrc.noConfusion)
        rw [hΦ.turn, hΦ.turn] at h
        exact .symm _ _ h
      · push Not at hc
        obtain ⟨e, he, hSe, hle, hrel⟩ := hstep i hi hc
        exact ⟨e, 0, he, hSe, hle, hrel⟩
  | .comp f g, vb, tb, Φ, Lk, hnd, hW, hone, hwl, hΦ, hL, hT, hcup, hcap, hne, i, hi => by
      have hor := (Bool.or_eq_false_iff.mp (occRead_recipeC NT ws ra cutsAt carries f g)).1
      have hndf := (List.nodup_append.mp hnd).1
      have hndg := (List.nodup_append.mp hnd).2.1
      have hposf : ∀ x ∈ Expr.positions ws0 f, x ∈ Expr.positions ws0 (.comp f g) := fun x hx => by
        simp only [Expr.positions, Expr.addresses, List.flatMap_append, List.mem_append] at hx ⊢
        exact Or.inl hx
      have hposg : ∀ x ∈ Expr.positions ws0 g, x ∈ Expr.positions ws0 (.comp f g) := fun x hx => by
        simp only [Expr.positions, Expr.addresses, List.flatMap_append, List.mem_append] at hx ⊢
        exact Or.inr hx
      have hof : ∀ e : (ℕ × ℕ) × Bool, ∀ k, e.1 ∈ Expr.positions ws0 f →
          endOrig NT ws ra cutsAt segs X letterCup tabOrig (.comp f g) vb tb e k =
            endOrig NT ws ra cutsAt segs X letterCup tabOrig f vb tb e k := fun e k he => by
        simp only [endOrig, Expr.addr_of_mem_positions ws0 he, ↓reduceIte]
      have hog : ∀ e : (ℕ × ℕ) × Bool, ∀ k, e.1 ∈ Expr.positions ws0 g →
          endOrig NT ws ra cutsAt segs X letterCup tabOrig (.comp f g) vb tb e k =
            PosSrc.through (outOrigins X ws letterCup tabOrig (recipeC NT ws ra cutsAt f) vb tb)
              (endOrig NT ws ra cutsAt segs X letterCup tabOrig g (vb + nVars (recipeC NT ws ra cutsAt f))
                (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) e k) := fun e k he => by
        have : e.1.1 ∉ f.addresses := fun h =>
          List.disjoint_of_nodup_append hnd h (Expr.addr_of_mem_positions ws0 he)
        simp only [endOrig, this, ↓reduceIte]
      have hcT : nTurns X ws letterCup (recipeC NT ws ra cutsAt (.comp f g)) =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) + nTurns X ws letterCup (recipeC NT ws ra cutsAt g) :=
        nTurns_comp X ws letterCup _ _
      rw [hcT] at hi
      by_cases hif : i < nTurns X ws letterCup (recipeC NT ws ra cutsAt f)
      · rcases turn_endOrig f vb tb Φ Lk hndf hW.1 (fun x hx => hone x (hposf x hx))
          (fun a ha => hwl a (List.mem_append_left _ ha)) hΦ (hL.comp_left hor)
          (fun c hc => hT c (List.mem_append_left _ hc))
          (fun w hw => hcup w (List.mem_append_left _ hw)) (fun w hw => hcap w (List.mem_append_left _ hw))
          (fun e k he hS hk => by rw [← hof e k he]; exact hne e k (hposf _ he) hS hk) i hif with
          ⟨e, k, he, hS, hk, hrel⟩ | h
        · exact Or.inl ⟨e, k, hposf _ he, hS, hk, by rw [hof e k he]; exact hrel⟩
        · exact Or.inr h
      · rcases turn_endOrig g (vb + nVars (recipeC NT ws ra cutsAt f))
          (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (Φ ∘ PosSrc.through (outOrigins X ws letterCup tabOrig (recipeC NT ws ra cutsAt f) vb tb)) Lk hndg hW.2.1
          (fun x hx => hone x (hposg x hx)) (fun a ha => hwl a (List.mem_append_right _ ha)) (hΦ.through _)
          (hL.comp_right hΦ hor) (fun c hc => hT c (List.mem_append_right _ hc))
          (fun w hw => hcup w (List.mem_append_right _ hw)) (fun w hw => hcap w (List.mem_append_right _ hw))
          (fun e k he hS hk => by
            have := hne e k (hposg _ he) hS hk
            rw [hog e k he] at this
            exact this) (i - nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (by omega) with
          ⟨e, k, he, hS, hk, hrel⟩ | h
        · refine Or.inl ⟨e, k, hposg _ he, hS, hk, ?_⟩
          rw [hog e k he, show tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f) +
            (i - nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) = tb + i by omega] at *
          exact hrel
        · rw [show tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f) +
            (i - nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) = tb + i by omega] at h
          exact Or.inr h
  | .tensor f g, vb, tb, Φ, Lk, hnd, hW, hone, hwl, hΦ, hL, hT, hcup, hcap, hne, i, hi => by
      have hndf := (List.nodup_append.mp hnd).1
      have hndg := (List.nodup_append.mp hnd).2.1
      have hposf : ∀ x ∈ Expr.positions ws0 f, x ∈ Expr.positions ws0 (.tensor f g) := fun x hx => by
        simp only [Expr.positions, Expr.addresses, List.flatMap_append, List.mem_append] at hx ⊢
        exact Or.inl hx
      have hposg : ∀ x ∈ Expr.positions ws0 g, x ∈ Expr.positions ws0 (.tensor f g) := fun x hx => by
        simp only [Expr.positions, Expr.addresses, List.flatMap_append, List.mem_append] at hx ⊢
        exact Or.inr hx
      have hof : ∀ e : (ℕ × ℕ) × Bool, ∀ k, e.1 ∈ Expr.positions ws0 f →
          endOrig NT ws ra cutsAt segs X letterCup tabOrig (.tensor f g) vb tb e k =
            endOrig NT ws ra cutsAt segs X letterCup tabOrig f vb tb e k := fun e k he => by
        simp only [endOrig, Expr.addr_of_mem_positions ws0 he, ↓reduceIte]
      have hog : ∀ e : (ℕ × ℕ) × Bool, ∀ k, e.1 ∈ Expr.positions ws0 g →
          endOrig NT ws ra cutsAt segs X letterCup tabOrig (.tensor f g) vb tb e k =
            PosSrc.shiftInp (inLen ws (recipeC NT ws ra cutsAt f))
              (endOrig NT ws ra cutsAt segs X letterCup tabOrig g (vb + nVars (recipeC NT ws ra cutsAt f))
                (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) e k) := fun e k he => by
        have : e.1.1 ∉ f.addresses := fun h =>
          List.disjoint_of_nodup_append hnd h (Expr.addr_of_mem_positions ws0 he)
        simp only [endOrig, this, ↓reduceIte]
      have hcT : nTurns X ws letterCup (recipeC NT ws ra cutsAt (.tensor f g)) =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) + nTurns X ws letterCup (recipeC NT ws ra cutsAt g) :=
        nTurns_tensor X ws letterCup _ _
      rw [hcT] at hi
      by_cases hif : i < nTurns X ws letterCup (recipeC NT ws ra cutsAt f)
      · rcases turn_endOrig f vb tb Φ Lk hndf hW.1 (fun x hx => hone x (hposf x hx))
          (fun a ha => hwl a (List.mem_append_left _ ha)) hΦ hL.tensor_left
          (fun c hc => hT c (List.mem_append_left _ hc))
          (fun w hw => hcup w (List.mem_append_left _ hw)) (fun w hw => hcap w (List.mem_append_left _ hw))
          (fun e k he hS hk => by rw [← hof e k he]; exact hne e k (hposf _ he) hS hk) i hif with
          ⟨e, k, he, hS, hk, hrel⟩ | h
        · exact Or.inl ⟨e, k, hposf _ he, hS, hk, by rw [hof e k he]; exact hrel⟩
        · exact Or.inr h
      · rcases turn_endOrig g (vb + nVars (recipeC NT ws ra cutsAt f))
          (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (Φ ∘ PosSrc.shiftInp (inLen ws (recipeC NT ws ra cutsAt f))) Lk hndg hW.2
          (fun x hx => hone x (hposg x hx)) (fun a ha => hwl a (List.mem_append_right _ ha)) (hΦ.shiftInp _)
          hL.tensor_right (fun c hc => hT c (List.mem_append_right _ hc))
          (fun w hw => hcup w (List.mem_append_right _ hw)) (fun w hw => hcap w (List.mem_append_right _ hw))
          (fun e k he hS hk => by
            have := hne e k (hposg _ he) hS hk
            rw [hog e k he] at this
            exact this) (i - nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (by omega) with
          ⟨e, k, he, hS, hk, hrel⟩ | h
        · refine Or.inl ⟨e, k, hposg _ he, hS, hk, ?_⟩
          rw [hog e k he, show tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f) +
            (i - nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) = tb + i by omega] at *
          exact hrel
        · rw [show tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f) +
            (i - nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) = tb + i by omega] at h
          exact Or.inr h

end Turns

end SymPlGH.Record.Direct
