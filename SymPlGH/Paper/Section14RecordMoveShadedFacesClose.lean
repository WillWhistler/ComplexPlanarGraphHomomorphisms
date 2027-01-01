module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesValue
public import SymPlGH.Paper.Section14OpenUnmarkedGhosts

/-!
# The closings of the removed crossings in the merged content (proof of Lemma 14.23)

Each crossing that the normal forms remove on a leg that ends nowhere (`NormStep.stub`) has its two sides next to each
other in the reading of the merged face, and the record closes the content there (`ENode.close`, `stubCloses`). A
closing at an index list cut around the two sides is the sum over the letters of the near side of the content with
the far side reading them reversed (`closeOut_f`); when the letters of the content are those of the legs, this is the
sum over the names of the two sides against their cup (`sumVars_cap`). Over all removed crossings, the last closing
reads, at the legs left, the sum over the names of all the sides removed of the product of their cups and the old
content (`stubCloses_value`): an order-free form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **A closing at an index list cut after `i` letters.** -/
theorem closeOut_f (dim : ℕ → ℕ) (i m : ℕ) (x : NVal) (p s : List ℕ) (hp : p.length = i) :
    (NVal.closeOut dim i m x).f (p ++ s) [] =
      sumOver dim ((x.tgt.drop i).take m) (fun u => x.f (p ++ u ++ u.reverse ++ s) []) := by
  simp only [NVal.closeOut]
  rw [List.take_left' hp, List.drop_left' hp]

/-- A sum over the assignments of a word depends only on the dimensions of its letters. -/
theorem sumOver_dims (dim : ℕ → ℕ) : ∀ (w w' : Word), w.map (fun a => dim a.1) = w'.map (fun a => dim a.1) →
    ∀ f : List ℕ → ℂ, sumOver dim w f = sumOver dim w' f
  | [], [], _, f => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: w, b :: w', h, f => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [sumOver]
    rw [h.1]
    exact Finset.sum_congr rfl fun i _ => sumOver_dims dim w w' h.2 _

/-- The dimensions of the letters at a list of legs. -/
def legDims (dim : ℕ → ℕ) (ltr : ℕ → Letter) (L : List ℕ) : List ℕ := L.map fun n => dim (ltr n).1

/-- The cup of two sides: the far side reads the near side reversed. -/
def sideCup (A B : List ℕ) (ℓ : ℕ → ℕ) : ℂ := if B.map ℓ = (A.map ℓ).reverse then 1 else 0

/-- **One closing in the order-free form**: at the legs `P S` left, the sum over the names of the two sides `A B` of
their cup times the old content at `P A B S`, when the letters of the content are those of the legs and the far side
reads the dual of the near side. -/
theorem closeOut_sumVars (dim : ℕ → ℕ) (ltr : ℕ → Letter) (x : NVal) (P A B S : List ℕ)
    (hnd : (P ++ A ++ B ++ S).Nodup) (hdims : x.tgt.map (fun a => dim a.1) = legDims dim ltr (P ++ A ++ B ++ S))
    (hB : B.map ltr = WordNode.dualWord (A.map ltr)) (ℓ : ℕ → ℕ) :
    (NVal.closeOut dim P.length A.length x).f ((P ++ S).map ℓ) [] =
      sumVars (fun n => dim (ltr n).1) (A ++ B) (fun ℓ' => sideCup A B ℓ' * x.f ((P ++ A ++ B ++ S).map ℓ') []) ℓ := by
  rw [List.map_append, closeOut_f dim _ _ x _ _ (by simp)]
  have hAB : (A ++ B).Nodup := by
    have := hnd; simp only [List.nodup_append, List.append_assoc] at this ⊢
    exact ⟨this.2.1.1, this.2.1.2.1.1, fun a ha b hb => this.2.1.2.2 a ha b (List.mem_append_left _ hb)⟩
  have hfree : ∀ n ∈ P, n ∉ A ++ B := by
    intro n hn hm
    have := hnd; rw [List.append_assoc, List.append_assoc, List.nodup_append] at this
    exact this.2.2 n hn n (by simp only [List.mem_append] at hm ⊢; tauto) rfl
  have hfree' : ∀ n ∈ S, n ∉ A ++ B := by
    intro n hn hm
    have := hnd; rw [List.nodup_append] at this
    exact this.2.2 n (by simp only [List.mem_append] at hm ⊢; tauto) n hn rfl
  have hcap := sumVars_cap dim ltr hAB rfl hB hfree hfree' (fun l => x.f l []) ℓ
  rw [show (fun ℓ' => sideCup A B ℓ' * x.f ((P ++ A ++ B ++ S).map ℓ') []) =
    (fun ℓ' => (if B.map ℓ' = (A.map ℓ').reverse then 1 else 0) * (fun l => x.f l []) ((P ++ A ++ B ++ S).map ℓ'))
    from rfl, hcap]
  refine sumOver_dims dim _ _ ?_ _
  have hl : (x.tgt.drop P.length).take A.length = ((x.tgt.drop P.length).take A.length) := rfl
  have e := congrArg (fun L => (L.drop P.length).take A.length) hdims
  simp only [legDims, List.map_append, List.map_drop, List.map_take] at e
  rw [List.map_take, List.map_drop, e]
  simp [List.drop_left', List.take_left']

/-! ## All the closings -/

theorem take_drop_block {α : Type} (X Y Z W : List α) (n k : ℕ) (hn : n = X.length)
    (hk : k = X.length + Y.length + Z.length) : (X ++ Y ++ Z ++ W).take n ++ (X ++ Y ++ Z ++ W).drop k = X ++ W := by
  subst hn hk
  rw [show X ++ Y ++ Z ++ W = X ++ (Y ++ Z ++ W) by simp, List.take_left' rfl]
  congr 1
  rw [show X ++ (Y ++ Z ++ W) = (X ++ Y ++ Z) ++ W by simp]
  exact List.drop_left' (by simp; omega)

/-- The near side of a removed crossing. -/
def stubNear (ws : WordProgram) (nm : Naming) (x : ℕ × ℕ × Bool) : List ℕ := names nm x.1 nearSide 0 (ws.word x.2.1).length
/-- The far side of a removed crossing. -/
def stubFar (ws : WordProgram) (nm : Naming) (x : ℕ × ℕ × Bool) : List ℕ := names nm x.1 farSide 0 (ws.word x.2.1).length

/-- **The names of the sides of the removed crossings**, the last crossing first. -/
def closeNames (ws : WordProgram) (nm : Naming) : List (ℕ × ℕ × Bool) → List ℕ
  | [] => []
  | x :: rest => closeNames ws nm rest ++ (stubNear ws nm x ++ stubFar ws nm x)

/-- **The cups of the removed crossings.** -/
def closeCups (ws : WordProgram) (nm : Naming) : List (ℕ × ℕ × Bool) → (ℕ → ℕ) → ℂ
  | [], _ => 1
  | x :: rest, ℓ => closeCups ws nm rest ℓ * sideCup (stubNear ws nm x) (stubFar ws nm x) ℓ

theorem sideCup_congr {A B : List ℕ} {ℓ₁ ℓ₂ : ℕ → ℕ} (h : ∀ n ∈ A ++ B, ℓ₁ n = ℓ₂ n) :
    sideCup A B ℓ₁ = sideCup A B ℓ₂ := by
  unfold sideCup
  rw [List.map_congr_left fun n hn => h n (List.mem_append_left _ hn),
    List.map_congr_left fun n hn => h n (List.mem_append_right _ hn)]

theorem closeCups_congr (ws : WordProgram) (nm : Naming) :
    ∀ (l : List (ℕ × ℕ × Bool)) {ℓ₁ ℓ₂ : ℕ → ℕ}, (∀ n ∈ closeNames ws nm l, ℓ₁ n = ℓ₂ n) →
      closeCups ws nm l ℓ₁ = closeCups ws nm l ℓ₂
  | [], _, _, _ => rfl
  | x :: rest, ℓ₁, ℓ₂, h => by
    simp only [closeCups]
    rw [closeCups_congr ws nm rest fun n hn => h n (by simp [closeNames, hn]),
      sideCup_congr fun n hn => h n (by simp only [closeNames, List.mem_append] at hn ⊢; exact .inr hn)]

/-- **The removed crossings close in turn**: each one's two sides stand next to each other in the reading left by the
crossings before it, the letters after its near side and before its far side as many as the letters of its legs,
and its far side reads the dual of its near side. -/
def CloseOK (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter) : List (ℕ × ℕ × Bool) → List RItem → Prop
  | [], _ => True
  | x :: rest, its => ∃ P S : List ℕ,
      readingLegs ws nm its = P ++ stubNear ws nm x ++ stubFar ws nm x ++ S ∧
      sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ x.1)) = P.length ∧
      readingLegs ws nm (its.filter fun it => decide (it.key ≠ x.1)) = P ++ S ∧
      (stubFar ws nm x).map ltr = WordNode.dualWord ((stubNear ws nm x).map ltr) ∧
      CloseOK ws nm ltr rest (its.filter fun it => decide (it.key ≠ x.1))

theorem length_stubNear (ws : WordProgram) (nm : Naming) (x : ℕ × ℕ × Bool) :
    (stubNear ws nm x).length = (ws.word x.2.1).length := length_names _ _ _ _ _

theorem length_stubFar (ws : WordProgram) (nm : Naming) (x : ℕ × ℕ × Bool) :
    (stubFar ws nm x).length = (ws.word x.2.1).length := length_names _ _ _ _ _

/-- **The value after all the closings** (the order-free form): at the legs left, the sum over the names of the sides of
the removed crossings of the product of their cups and the content before them; the letters of the last node are
those of the legs left; and the names summed are legs of the reading. -/
theorem stubCloses_value (K : RecordKit) (r : Record) (nm : Naming) (ltr : ℕ → Letter) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (a n : ℕ), a < n →
      (∃ post, r.exprs.drop n = (stubCloses r.program l its a n).1 ++ post) →
      (readingLegs r.program nm its).Nodup →
      (nodeValue K r a).tgt.map (fun c => K.A.dim c.1) = legDims K.A.dim ltr (readingLegs r.program nm its) →
      CloseOK r.program nm ltr l its →
      (∀ ℓ : ℕ → ℕ, (nodeValue K r (stubCloses r.program l its a n).2.2).f
          ((readingLegs r.program nm (stubCloses r.program l its a n).2.1).map ℓ) [] =
        sumVars (fun m => K.A.dim (ltr m).1) (closeNames r.program nm l)
          (fun ℓ' => closeCups r.program nm l ℓ' * (nodeValue K r a).f ((readingLegs r.program nm its).map ℓ') []) ℓ) ∧
      (nodeValue K r (stubCloses r.program l its a n).2.2).tgt.map (fun c => K.A.dim c.1) =
        legDims K.A.dim ltr (readingLegs r.program nm (stubCloses r.program l its a n).2.1) ∧
      (∀ m ∈ closeNames r.program nm l, m ∈ readingLegs r.program nm its) ∧
      (readingLegs r.program nm (stubCloses r.program l its a n).2.1).Nodup ∧
      (∀ m ∈ readingLegs r.program nm (stubCloses r.program l its a n).2.1, m ∈ readingLegs r.program nm its)
  | [], its, a, n, _, _, hnd, hdims, _ => by
    refine ⟨fun ℓ => ?_, hdims, by simp [closeNames], hnd, fun m hm => hm⟩
    simp only [stubCloses, closeNames, closeCups, sumVars, one_mul]
  | x :: rest, its, a, n, ha, ⟨post, hex⟩, hnd, hdims, ⟨P, S, hL, hi, hL', hY, hrest⟩ => by
    set its' := its.filter fun it => decide (it.key ≠ x.1) with hits'
    set A := stubNear r.program nm x
    set B := stubFar r.program nm x
    have hlA : A.length = (r.program.word x.2.1).length := length_stubNear _ _ _
    have hlB : B.length = (r.program.word x.2.1).length := length_stubFar _ _ _
    -- the node at `n`
    have hn : r.exprs[n]? = some (.close a (sbItemsLen r.program (its.takeWhile fun it => decide (it.key ≠ x.1)))
        x.2.1) := by
      have := congrArg (fun L => L[0]?) hex
      simp only [List.getElem?_drop, Nat.add_zero] at this
      rw [this]
      rfl
    have v₁ : nodeValue K r n = NVal.closeOut K.A.dim P.length A.length (nodeValue K r a) := by
      rw [nodeValue_close_of hn ha, hi, hlA]
    have hnd₀ : (P ++ A ++ B ++ S).Nodup := hL ▸ hnd
    have hdims₀ : (nodeValue K r a).tgt.map (fun c => K.A.dim c.1) = legDims K.A.dim ltr (P ++ A ++ B ++ S) :=
      hL ▸ hdims
    -- the letters after the closing
    have hdims₁ : (nodeValue K r n).tgt.map (fun c => K.A.dim c.1) = legDims K.A.dim ltr (readingLegs r.program nm its') := by
      rw [v₁, hL']
      simp only [NVal.closeOut, List.map_append, List.map_take, List.map_drop, hdims₀, legDims]
      exact take_drop_block _ _ _ _ _ _ (by simp) (by simp; omega)
    have hnd₁ : (readingLegs r.program nm its').Nodup := by
      rw [hL']
      have := hnd₀
      simp only [List.nodup_append, List.append_assoc, List.mem_append] at this ⊢
      exact ⟨this.1, this.2.1.2.1.2.1, fun a ha b hb => this.2.2 a ha b (.inr (.inr hb))⟩
    have hex₁ : r.exprs.drop (n + 1) = (stubCloses r.program rest its' n (n + 1)).1 ++ post := by
      have := congrArg List.tail hex
      rw [List.tail_drop] at this
      rw [this]
      rfl
    obtain ⟨ih, ihd, ihm, ihnd, ihsub⟩ := stubCloses_value K r nm ltr rest its' n (n + 1) (by omega) ⟨post, hex₁⟩ hnd₁
      hdims₁ hrest
    have hfin : (stubCloses r.program (x :: rest) its a n).2 = (stubCloses r.program rest its' n (n + 1)).2 := rfl
    rw [hfin]
    have hsubL : ∀ m ∈ readingLegs r.program nm its', m ∈ readingLegs r.program nm its := by
      intro m hm; rw [hL', List.mem_append] at hm; rw [hL]; simp only [List.mem_append]; tauto
    refine ⟨fun ℓ => ?_, ihd, ?_, ihnd, fun m hm => hsubL m (ihsub m hm)⟩
    · rw [ih ℓ]
      have hstep : ∀ ℓ' : ℕ → ℕ, (nodeValue K r n).f ((readingLegs r.program nm its').map ℓ') [] =
          sumVars (fun m => K.A.dim (ltr m).1) (A ++ B)
            (fun ℓ'' => sideCup A B ℓ'' * (nodeValue K r a).f ((readingLegs r.program nm its).map ℓ'') []) ℓ' := by
        intro ℓ'
        rw [v₁, hL', hL]
        exact closeOut_sumVars K.A.dim ltr _ P A B S hnd₀ hdims₀ hY ℓ'
      have hdis : ∀ m ∈ closeNames r.program nm rest, m ∉ A ++ B := by
        intro m hm hAB
        have hm' := ihm m hm
        rw [hL'] at hm'
        have := hnd₀
        simp only [List.nodup_append, List.append_assoc, List.mem_append] at this hAB hm'
        rcases hm' with hm' | hm'
        · rcases hAB with h | h
          · exact this.2.2 m hm' m (.inl h) rfl
          · exact this.2.2 m hm' m (.inr (.inl h)) rfl
        · rcases hAB with h | h
          · exact this.2.1.2.2 m h m (.inr hm') rfl
          · exact this.2.1.2.1.2.2 m h m hm' rfl
      have e : ∀ ℓ', closeCups r.program nm rest ℓ' * (nodeValue K r n).f ((readingLegs r.program nm its').map ℓ') [] =
          sumVars (fun m => K.A.dim (ltr m).1) (A ++ B) (fun ℓ'' => closeCups r.program nm rest ℓ'' *
            (sideCup A B ℓ'' * (nodeValue K r a).f ((readingLegs r.program nm its).map ℓ'') [])) ℓ' := by
        intro ℓ'
        rw [hstep]
        exact (sumVars_factor _ _ (fun ℓ'' => closeCups r.program nm rest ℓ'') _ ℓ'
          (fun ℓ'' hℓ'' => closeCups_congr _ _ rest fun m hm => hℓ'' m (hdis m hm))).symm
      rw [sumVars_congr _ _ _ _ _ e, closeNames, sumVars_append]
      refine sumVars_congr _ _ _ _ _ fun ℓ' => sumVars_congr _ _ _ _ _ fun ℓ'' => ?_
      simp only [closeCups]
      ring
    · intro m hm
      simp only [closeNames, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hsubL m (ihm m hm)
      · rw [hL]; simp only [List.mem_append]; tauto

end SymPlGH.Paper.Section14Record
