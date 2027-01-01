module

public import SymPlGH.Even.Direct.White.WhitePetalConnect
public import SymPlGH.Even.Direct.StepWords

/-!
# The words of the ribbons written by the loop passage of the petal

Lemma 14.11. The fusion of the corner `P_i` into the hub
COPY node and the bare loop create no ribbon (`wordsVia_loopFuse`, `wordsVia_bareLoop`); the loop passage creates the
ribbons of the corner pass (the renamed old ribbons of the passed leaves, the new leg, the two bundles) and of the
clearing of the stem of `P_j` (its two bundles, the middles of the moved chain and the new legs), each with its word
(`petalConnect_words`). Every other ribbon keeps its word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The loop fusion keeps the names correct. -/
theorem loopFuse_namesOK (m : Macro) (h : NamesOK m) (s : Bool) (ℓ₁ ℓ₂ h₀ a b : ℕ) (X : List ℕ) :
    NamesOK (T.loopFuse m s ℓ₁ ℓ₂ h₀ a b X) :=
  h.replaceRegion _ _ _ [] (by simp) (by simp) (by simp)

/-- The fusion of a corner into the hub COPY node creates no ribbon. -/
theorem wordsVia_loopFuse (m : Macro) (s : Bool) (ℓ₁ ℓ₂ h₀ a b : ℕ) (X : List ℕ) :
    WordsVia m (T.loopFuse m s ℓ₁ ℓ₂ h₀ a b X) (fun _ _ => False) :=
  (wordsVia_replaceRegion m _ _ [h₀] [] (by simp) (by simp)).mono fun _ _ ⟨_,ha,_⟩ => by simp at ha

/-- The bare loop keeps the names correct. -/
theorem bareLoop_namesOK (m : Macro) (h : NamesOK m) (s : Bool) (ℓ₁ ℓ₂ h₀ a b : ℕ) (X₁ X₂ : List ℕ) :
    NamesOK (T.bareLoop m s ℓ₁ ℓ₂ h₀ a b X₁ X₂) :=
  h.replaceRegion _ _ _ [] (by simp) (by simp) (by simp)

/-- The bare loop creates no ribbon. -/
theorem wordsVia_bareLoop (m : Macro) (s : Bool) (ℓ₁ ℓ₂ h₀ a b : ℕ) (X₁ X₂ : List ℕ) :
    WordsVia m (T.bareLoop m s ℓ₁ ℓ₂ h₀ a b X₁ X₂) (fun _ _ => False) :=
  (wordsVia_replaceRegion m _ _ [ℓ₁,h₀] [] (by simp) (by simp)).mono fun _ _ ⟨_,ha,_⟩ => by simp at ha

/-- **The words after the loop passage** (Section 14): the ribbons created by the corner pass of `P_i` over `F`
and by the clearing of the stem of `P_j`, each with its word; every other ribbon keeps its word. -/
theorem petalConnect_words (m : Macro) (hok : NamesOK m) (s : Bool) (rx : ℕ) (Lx : List StripLink) (ax hx : ℕ)
    (fs : List FringeLeaf) (bx rb : ℕ) (Ob : List ℕ) (Lb : List StripLink) (hb : ℕ) (σ : ℕ → ℕ) (g B B' : ℕ)
    (tb : List (ℕ × ℕ × ℕ)) (Bc Bc' e₀ : ℕ)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (ndPass : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs))).Nodup)
    (inI : ∀ e ∈ hx :: pathInternal fs, e ∈ m.2.1.map Prod.fst)
    (inOld : ∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst) (inℓ : linkEnd rx Lx ∈ m.2.1.map Prod.fst)
    (inRoot : rb ∈ m.2.1.map Prod.fst) (rbPath : rb ∉ hx :: pathInternal fs)
    (rootOut : rb ∉ (linkLegs rb Lb).tail.dropLast)
    (inCross : ∀ e ∈ (chainCross Lb).map Prod.fst, e ∈ m.2.1.map Prod.fst ∧ e ∉ hx :: pathInternal fs)
    (clearFresh : ∀ x ∈ Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb),
      x ∉ m.2.1.map Prod.fst ∧ x ∉ (fs.flatMap leafOld).map σ ++ [g,B,B'])
    (ndClear : (Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb)).Nodup) :
    NamesOK (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) ∧
      WordsVia m (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) (fun e w =>
        ((∃ e' ∈ fs.flatMap leafOld, e = σ e' ∧ w = macroWord m e') ∨ (e = g ∧ w = macroWord m (linkEnd rx Lx)) ∨
          ((e = B ∨ e = B') ∧ w = crossWord (macroWord m) (pathCrossings fs))) ∨
        ((Lb ≠ [] ∧ (e = Bc ∨ e = Bc' ∨ e ∈ chainMiddles tb) ∧
            w = crossWord (macroWord (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀)) (chainCross Lb)) ∨
          (Lb ≠ [] ∧ e ∈ tb.map (·.2.1) ∧
            w = macroWord (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) rb))) := by
  unfold petalConnect
  split_ifs with bare
  · exact ⟨T.bareLoop_namesOK m hok s _ _ _ _ _ _ _,(T.wordsVia_bareLoop m s _ _ _ _ _ _ _).mono fun _ _ h => h.elim⟩
  set m₁ := T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ with hm₁
  obtain ⟨ok₁,w₁⟩ := T.passOpt_words m hok s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ freshNew ndPass inI inOld inℓ
  have keep₁ := (T.passOpt_names m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).1
  -- a ribbon new for the clearing is not a ribbon after the pass
  have out₁ : ∀ x, x ∉ m.2.1.map Prod.fst → x ∉ (fs.flatMap leafOld).map σ ++ [g,B,B'] →
      x ∉ m₁.2.1.map Prod.fst := by
    intro x hm hp hx₁
    rcases w₁ x hx₁ with ⟨h',-⟩ | h'
    · exact hm h'
    · apply hp
      rcases h' with ⟨e',he',rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl | rfl,-⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem he')
      · simp
      · simp
      · simp
  have ndC := ndClear
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at ndC
  obtain ⟨⟨BcBc',BcT,BcM⟩,⟨Bc'T,Bc'M⟩,-⟩ := ndC
  obtain ⟨ok₂,w₂⟩ := T.clearOpt_words m₁ ok₁ s rb Lb tb Bc Bc' e₀ (keep₁ rb inRoot rbPath) rootOut
    (fun e he => keep₁ e (inCross e he).1 (inCross e he).2)
    (out₁ Bc (clearFresh Bc (by simp)).1 (clearFresh Bc (by simp)).2)
    (out₁ Bc' (clearFresh Bc' (by simp)).1 (clearFresh Bc' (by simp)).2) BcBc'
    (fun x hx' => by
      have hc := clearFresh x (by simp [hx'])
      refine ⟨out₁ x hc.1 hc.2,fun e => ?_,fun e => ?_⟩
      · rw [e] at hx'
        rcases List.mem_append.mp hx' with h' | h'
        · exact BcT h'
        · exact BcM h'
      · rw [e] at hx'
        rcases List.mem_append.mp hx' with h' | h'
        · exact Bc'T h'
        · exact Bc'M h')
    (List.nodup_cons.mp (List.nodup_cons.mp ndClear).2).2
  refine ⟨T.loopFuse_namesOK _ ok₂ s _ _ _ _ _ _,?_⟩
  exact ((w₁.trans w₂).trans (T.wordsVia_loopFuse _ s _ _ _ _ _ _)).mono fun e w h => by
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr h
    · exact h.elim

end ReplayTable

end SymPlGH.Record.Direct
