module

public import SymPlGH.Even.Direct.Lifted.LiftedAtoms
/-!
# Trees of readers and identities at the lifts

Lemmas 14.34 and 14.37, read at the lifts.

The read pieces of a node, its read layers, the readers of the fresh outputs of a table and the read layers of a cut are
built from identities and readers by composites and tensor products (`IsReadTree`). Their top labels are `1`, so their
tensor products move nothing, and at every lift they carry a selected word unchanged when every reader reads at its slot
of the tuple the position of its letter (`ReadsOKL`, `readTree_flow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Trees

variable {n : ℕ} {S : CouponSignature n}

/-- **A tree of readers and identities.** -/
def IsReadTree : CExpr S → Prop
  | .identity _ => True
  | .read _ => True
  | .comp f g => IsReadTree f ∧ IsReadTree g
  | .tensor f g => IsReadTree f ∧ IsReadTree g
  | _ => False

variable {readers : Fin n → ℕ} {d : ℕ} (ws : WordProgram)

/-- **Every reader of a tree reads the position of its letter** at its slot of the tuple: a reader reads a word of its
one letter at the slot of the tuple, a composite asks both arms on the word, a tensor product its arms on their parts
of the word. -/
def ReadsOKL : CExpr S → List (Fin d) → TSel readers → Prop
  | .identity _, _, _ => True
  | .read a, y, σ => TSel.letters σ = [a] ∧ y.head?.map Fin.val = some (σ.pos 0)
  | .comp f g, y, σ => ReadsOKL f (y.take (nVars f)) σ ∧ ReadsOKL g (y.drop (nVars f)) σ
  | .tensor f g, y, σ => ReadsOKL f (y.take (nVars f)) (σ.take (inLen ws f)) ∧
      ReadsOKL g (y.drop (nVars f)) (σ.drop (inLen ws f))
  | _, _, _ => False

end Trees

section Flow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- **The top label of a tree of readers is `1`**, when the lifts fix the label `1`. -/
theorem topCL_readTree (hact1 : ∀ t, act t 1 = 1) :
    ∀ (c : CExpr R₀.signature), IsReadTree c → ∀ (y : List (Fin d)) (ρ : H), topCL code act inProgram outP c y ρ = 1
  | .identity _, _, _, _ => rfl
  | .read _, _, _, _ => rfl
  | .comp f g, h, y, ρ => by
      simp only [topCL, topCL_readTree hact1 f h.1, topCL_readTree hact1 g h.2, hact1, one_mul]
  | .tensor f g, h, y, ρ => by
      simp only [topCL, topCL_readTree hact1 f h.1, topCL_readTree hact1 g h.2, hact1, one_mul]

/-- **A tree of readers carries a selected word unchanged at every lift** (Lemma 14.34), compatibly with the
strands, when every reader reads at its slot of the tuple the position of its letter. -/
theorem readTree_flow (hact1 : ∀ t, act t 1 = 1) :
    ∀ (c : CExpr R₀.signature), IsReadTree c → ∀ (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
      ReadsOKL ws c y σ →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t σ ∧
        T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t σ = σ
  | .identity _, _, _, _, _, _, _ => ⟨trivial, rfl⟩
  | .read a, _, ρ, y, t, σ, ⟨hl, hy⟩ => by
      obtain ⟨⟨b, i⟩, rfl⟩ : ∃ s, σ = [s] := by
        match σ, hl with
        | [s], _ => exact ⟨s, rfl⟩
      simp only [TSel.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      subst hl
      match y, hy with
      | s :: y', hy =>
        simp only [List.head?_cons, Option.map_some, Option.some.injEq, TSel.pos, List.getElem?_cons_zero,
          Option.getD_some] at hy
        refine ⟨?_, ?_⟩
        · simp only [LiftedLetters.StrandCompatibleCL, List.head?_cons, TSel.pos, List.getElem?_cons_zero,
            Option.map_some, Option.getD_some]
          exact hy.symm
        · have hb : s.val < R₀.readerCount b := hy ▸ i.isLt
          simp only [LiftedLetters.flowCL, readsSel, hb, ↓reduceDIte, Option.map_some, Option.getD_some]
          congr 2
          exact Fin.ext hy
  | .comp f g, h, ρ, y, t, σ, ⟨hf, hg⟩ => by
      obtain ⟨cf, ff⟩ := readTree_flow hact1 f h.1 ρ _ (t.take (nTurns X ws letterCup f)) σ hf
      obtain ⟨cg, fg⟩ := readTree_flow hact1 g h.2 ρ _ (t.drop (nTurns X ws letterCup f)) σ hg
      refine ⟨?_, ?_⟩
      · simp only [LiftedLetters.StrandCompatibleCL]
        split_ifs
        exact ⟨cf, by rw [ff]; exact cg⟩
      · simp only [LiftedLetters.flowCL]
        rw [ff]
        exact fg
  | .tensor f g, h, ρ, y, t, σ, ⟨hf, hg⟩ => by
      have htop := topCL_readTree code act inProgram outP hact1 g h.2 (y.drop (nVars f)) ρ
      obtain ⟨cf, ff⟩ := readTree_flow hact1 f h.1 (permLift (outP g) ρ) _ (t.take (nTurns X ws letterCup f))
        (σ.take (inLen ws f)) hf
      obtain ⟨cg, fg⟩ := readTree_flow hact1 g h.2 ρ _ (t.drop (nTurns X ws letterCup f)) (σ.drop (inLen ws f)) hg
      refine ⟨?_, ?_⟩
      · simp only [LiftedLetters.StrandCompatibleCL, htop, T.moveSel_one]
        exact ⟨cf, cg⟩
      · simp only [LiftedLetters.flowCL, htop, T.moveSel_one]
        rw [ff, fg, List.take_append_drop]

end Flow

section Agree

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {d : ℕ} (ws : WordProgram)
  (sm : Fin R₀.letters → Bool)

/-- **Every reader of a tree reads a letter off the summed letters at the position of a typed word**: a reader reads
its one letter at its slot of the tuple, the position of the word there. -/
def ReadsAtL : CExpr R₀.signature → List (Fin d) → List (Fin R₀.letters) → SelWord RT → Prop
  | .identity _, _, _, _ => True
  | .read a, y, u, A => u = [a] ∧ sm a = false ∧ y.head?.map Fin.val = some (RT.posOf A 0)
  | .comp f g, y, u, A => ReadsAtL f (y.take (nVars f)) u A ∧ ReadsAtL g (y.drop (nVars f)) u A
  | .tensor f g, y, u, A => ReadsAtL f (y.take (nVars f)) (u.take (inLen ws f)) (A.take (inLen ws f)) ∧
      ReadsAtL g (y.drop (nVars f)) (u.drop (inLen ws f)) (A.drop (inLen ws f))
  | _, _, _, _ => False

/-- Agreement at the lifts is preserved by taking prefixes. -/
theorem SelAgreeL.take {u : List (Fin R₀.letters)} {σ : TSel R₀.readerCount} {A : SelWord RT}
    (h : SelAgreeL sm u σ A) (m : ℕ) : SelAgreeL sm (u.take m) (σ.take m) (A.take m) := by
  obtain ⟨hl, hA, hp⟩ := h
  refine ⟨?_, by simp [hA], fun i a hi hs => ?_⟩
  · change (σ.take m).map Sigma.fst = u.take m
    rw [List.map_take]
    change (TSel.letters σ).take m = u.take m
    rw [hl]
  · have him : i < m := by
      by_contra hc
      simp [hc] at hi
    have hi' : u[i]? = some a := by simpa [List.getElem?_take, him] using hi
    have := hp i a hi' hs
    simpa [TSel.pos, RecordDatum.posOf, List.getElem?_take, him] using this

/-- Agreement at the lifts is preserved by dropping prefixes. -/
theorem SelAgreeL.drop {u : List (Fin R₀.letters)} {σ : TSel R₀.readerCount} {A : SelWord RT}
    (h : SelAgreeL sm u σ A) (m : ℕ) : SelAgreeL sm (u.drop m) (σ.drop m) (A.drop m) := by
  obtain ⟨hl, hA, hp⟩ := h
  refine ⟨?_, by simp [hA], fun i a hi hs => ?_⟩
  · change (σ.drop m).map Sigma.fst = u.drop m
    rw [List.map_drop]
    change (TSel.letters σ).drop m = u.drop m
    rw [hl]
  · rw [List.getElem?_drop] at hi
    have := hp (m + i) a hi hs
    simpa [TSel.pos, RecordDatum.posOf, List.getElem?_drop] using this

/-- Reads at the lifts give admissible reads for agreeing selections. -/
theorem readsOKL_of_readsAtL :
    ∀ (c : CExpr R₀.signature) (y : List (Fin d)) (u : List (Fin R₀.letters)) (σ : TSel R₀.readerCount)
      (A : SelWord RT), SelAgreeL sm u σ A → ReadsAtL ws sm c y u A → ReadsOKL ws c y σ
  | .identity _, _, _, _, _, _, _ => trivial
  | .read a, y, u, σ, A, hσ, ⟨hu, hs, hy⟩ => by
      subst hu
      refine ⟨hσ.1, ?_⟩
      rw [hy, hσ.2.2 0 a rfl hs]
  | .comp f g, y, u, σ, A, hσ, ⟨hf, hg⟩ =>
      ⟨readsOKL_of_readsAtL f _ u σ A hσ hf, readsOKL_of_readsAtL g _ u σ A hσ hg⟩
  | .tensor f g, y, u, σ, A, hσ, ⟨hf, hg⟩ =>
      ⟨readsOKL_of_readsAtL f _ _ _ _ (hσ.take sm _) hf, readsOKL_of_readsAtL g _ _ _ _ (hσ.drop sm _) hg⟩

end Agree

section FlowAt

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)

/-- **A tree of readers carries every word agreeing with a typed word to itself at every lift**
(Lemma 14.34) when its readers read letters off the summed letters at the positions of the typed word. -/
theorem flowAtL_readTree (hact1 : ∀ t, act t 1 = 1) {c : CExpr R₀.signature} (hc : IsReadTree c) (ρ : H)
    (y t : List (Fin d)) (u : List (Fin R₀.letters)) (A : SelWord RT) (h : ReadsAtL ws sm c y u A) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ c y t u u A A := by
  intro σ hσ
  obtain ⟨hcomp, hflow⟩ := readTree_flow T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
    hact1 c hc ρ y t σ (readsOKL_of_readsAtL ws sm c y u σ A hσ h)
  exact ⟨hcomp, by rw [hflow]; exact hσ⟩

end FlowAt

end SymPlGH.Record.Direct
