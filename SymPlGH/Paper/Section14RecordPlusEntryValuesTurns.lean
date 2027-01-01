module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesNamesD
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStartChains

/-!
# The names at the occurrences of the flattened nodes (Section 14.10, Lemma 14.47; Lemma 14.37)

At an own occurrence `o` of a flattened node `X` (a root of its ribbon), the name of every letter of `X` is the image
of its value under `ν_X` by the member `a_o` (Lemma 14.47): the letter is joined to the reader of the start of
its run by a chain of letters whose transport follows the product of the member and of the values of the decorations
on its path (`namesAt_occ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)

variable {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- **The bends of the expansion with readers are bends of the tagged expansion**: the legs are readers, selections
and identities. -/
theorem mem_plusTagged_of_bend (htr : Cat.TransColour) (hcov : r.Covered Cat K) {o : ℕ} {e : CExpr P.R.signature}
    {q : ℕ × Bool} (hb : e = .cup q ∨ e = .cap q) (h : (o, e) ∈ leavesFrom (Record.plusD Cat K r) 0) :
    (o, e) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 := by
  obtain ⟨e', he, h1, h2⟩ := forall₂_mem_plusD (leaves_plusD Cat K r htr hcov) h
  rcases h2 with ⟨h3, -⟩ | h3
  · obtain ⟨a, b⟩ := e'
    simp only at h1 h3
    subst h1 h3
    exact he
  · exfalso
    obtain ⟨⟨i, j, o', a, -, -, hd⟩, -⟩ := h3
    simp only at hd
    unfold Record.legD PlusCatalogue.stdLegS PlusCatalogue.stdLeg at hd
    rcases hb with rfl | rfl <;> split_ifs at hd

/-- **The own occurrence of a flattened node at a bend**: the port of a cup or of a cap on a flattened node `X` is a
root of the ribbon of `X`, read forwards or backwards as the port. -/
theorem mem_directRoots_bend {o : ℕ} {e : CExpr P.R.signature} {q : ℕ × Bool} (hb : e = .cup q ∨ e = .cap q)
    (he : (o, e) ∈ leavesFrom (Record.plusTagged Cat K r).2 0) (hX : q.1 < Cat.n0 r.program) :
    (⟨o, 0, 0, q.2⟩ : OccBlock) ∈ Record.directRoots Cat K r q.1 := by
  have hp : leafPorts (Record.tws Cat K r) e = [(0, q)] := by rcases hb with rfl | rfl <;> rfl
  have hr : flatRoots (Record.tws Cat K r) (Cat.n0 r.program) (q.1 + 1) q.1 = [(q.1, 0, false)] := by
    simp [flatRoots, hX]
  unfold Record.directRoots
  refine List.mem_flatMap.mpr ⟨(o, e), he, ?_⟩
  rw [hp]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hr]
  obtain ⟨q1, q2⟩ := q
  cases q2 <;> simp

/-- **The names at an own occurrence** (Lemma 14.47, `a_o · ν_X`): at an own occurrence `B` of a flattened
node `X` whose letters have their names at its reference occurrence, every letter of `X` is joined to the reader of
the start of its run by a chain of letters whose transport follows the member of `B` times the product of the values
of the decorations on its path. -/
theorem namesAt_occ [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    {X : ℕ} (hX : X < Cat.n0 r.program) {C : Chain} (hC : Record.chainOfF Cat K r X = some C)
    (hN : NamesAt Cat wl K r TL hτ code passes y startVal X) {B : OccBlock}
    (hB : B ∈ Record.directRoots Cat K r X) :
    ∀ p < Record.flen Cat K r X, ∃ x₀,
      (x₀, ((Record.plusDecoProgram Cat wl K r).word X |>.getD p dfltDecoLetter).2.1.1) ∈
        varLetters (Record.plusD Cat K r) 0 0 ∧
      PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r))
        P.X (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x₀ (blockLetter (Record.tws Cat K r) X B p)
        (listHom hτ.act hτ.mul (Record.memberValD Cat K TL hτ code r y X B *
          Record.decoProd Cat K r TL hτ code y startVal
            ((Record.plusDecoProgram Cat wl K r).word X |>.getD p dfltDecoLetter).2.2)) := by
  intro p hp
  obtain ⟨x₀, hv, hch⟩ := hN p hp
  have hm := blockChainOK_member Cat K r TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec y hX hC hB p hp
  refine ⟨x₀, hv, ?_⟩
  have := hch.trans code act passes (fun _ => rfl) (fun _ => rfl) hσ hdualL hds hm
  rw [map_mul]
  exact this

/-- **The names at the letters of a bend** on a flattened node (Lemma 14.47): the letter `j` of the port of a
cup or of a cap at the leaf `o` on a flattened node `X`, whose letters have their names at its reference occurrence,
is joined to the reader of the start of its run by a chain of letters whose transport follows the member of the
occurrence of `X` at the bend times the product of the values of the decorations of the letter of `X` there. -/
theorem namesAt_bend [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    {o : ℕ} {e : CExpr P.R.signature} {q : ℕ × Bool} (hb : e = .cup q ∨ e = .cap q)
    (he : (o, e) ∈ leavesFrom (Record.plusD Cat K r) 0) (hX : q.1 < Cat.n0 r.program) {C : Chain}
    (hC : Record.chainOfF Cat K r q.1 = some C) (hN : NamesAt Cat wl K r TL hτ code passes y startVal q.1) :
    ∀ j < Record.flen Cat K r q.1, ∃ x₀,
      (x₀, ((Record.plusDecoProgram Cat wl K r).word q.1 |>.getD
        (if q.2 then Record.flen Cat K r q.1 - 1 - j else j) dfltDecoLetter).2.1.1) ∈
        varLetters (Record.plusD Cat K r) 0 0 ∧
      PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r))
        P.X (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x₀ (o, j)
        (listHom hτ.act hτ.mul (Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩ *
          Record.decoProd Cat K r TL hτ code y startVal
            ((Record.plusDecoProgram Cat wl K r).word q.1 |>.getD
              (if q.2 then Record.flen Cat K r q.1 - 1 - j else j) dfltDecoLetter).2.2)) := by
  intro j hj
  have hB := mem_directRoots_bend Cat K r hb (mem_plusTagged_of_bend Cat K r htr hcov hb he) hX
  have hp : (if q.2 then Record.flen Cat K r q.1 - 1 - j else j) < Record.flen Cat K r q.1 := by
    split <;> omega
  obtain ⟨x₀, hv, hch⟩ := namesAt_occ Cat wl K r TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec y
    startVal hX hC hN hB _ hp
  refine ⟨x₀, hv, ?_⟩
  have hbl : blockLetter (Record.tws Cat K r) q.1 ⟨o, 0, 0, q.2⟩
      (if q.2 then Record.flen Cat K r q.1 - 1 - j else j) = (o, j) := by
    have hl : ((Record.tws Cat K r).word q.1).length = Record.flen Cat K r q.1 := rfl
    unfold blockLetter
    simp only [hl, Prod.mk.injEq, true_and]
    cases q.2 <;> simp <;> omega
  rw [hbl] at hch
  exact hch

/-- **A letter of a reader of a text variable is a letter of a reader or of a reader layer.** -/
theorem varLetters_leaf {n : ℕ} {S : CouponSignature n} : ∀ (c : CExpr S) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ),
    (x, v) ∈ varLetters c vb o →
      (∃ a, (x.1, CExpr.read a) ∈ leavesFrom c o ∧ x.2 = 1) ∨
        ∃ ls j, (x.1, CExpr.select ls) ∈ leavesFrom c o ∧ j < ls.length ∧ x.2 = ls.length + j
  | .comp f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      have hl : leavesFrom (CExpr.comp f g) o = leavesFrom f o ++ leavesFrom g (o + leafCount f) := rfl
      rw [hl]
      rcases h with h | h
      · rcases varLetters_leaf f vb o x v h with ⟨a, h1, h2⟩ | ⟨ls, j, h1, h2, h3⟩
        · exact Or.inl ⟨a, List.mem_append_left _ h1, h2⟩
        · exact Or.inr ⟨ls, j, List.mem_append_left _ h1, h2, h3⟩
      · rcases varLetters_leaf g _ _ x v h with ⟨a, h1, h2⟩ | ⟨ls, j, h1, h2, h3⟩
        · exact Or.inl ⟨a, List.mem_append_right _ h1, h2⟩
        · exact Or.inr ⟨ls, j, List.mem_append_right _ h1, h2, h3⟩
  | .tensor f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      have hl : leavesFrom (CExpr.tensor f g) o = leavesFrom f o ++ leavesFrom g (o + leafCount f) := rfl
      rw [hl]
      rcases h with h | h
      · rcases varLetters_leaf f vb o x v h with ⟨a, h1, h2⟩ | ⟨ls, j, h1, h2, h3⟩
        · exact Or.inl ⟨a, List.mem_append_left _ h1, h2⟩
        · exact Or.inr ⟨ls, j, List.mem_append_left _ h1, h2, h3⟩
      · rcases varLetters_leaf g _ _ x v h with ⟨a, h1, h2⟩ | ⟨ls, j, h1, h2, h3⟩
        · exact Or.inl ⟨a, List.mem_append_right _ h1, h2⟩
        · exact Or.inr ⟨ls, j, List.mem_append_right _ h1, h2, h3⟩
  | .read a, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact Or.inl ⟨a, by simp [leavesFrom], rfl⟩
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, rfl, -⟩ := h
      exact Or.inr ⟨ls, j, by simp [leavesFrom], hj, rfl⟩
  | .occ _, _, _, _, _, h => by simp [varLetters] at h
  | .identity _, _, _, _, _, h => by simp [varLetters] at h
  | .cup _, _, _, _, _, h => by simp [varLetters] at h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h
  | .table _ _ _, _, _, _, _, h => by simp [varLetters] at h

/-- **A letter of a reader of a text variable has a typed letter.** -/
theorem leafEntry_of_varLetters {x : ℕ × ℕ} {v : ℕ} (h : (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0) :
    ∃ a, LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x a := by
  have hmem : ∀ {ℓ : CExpr P.R.signature}, (x.1, ℓ) ∈ leavesFrom (Record.plusD Cat K r) 0 →
      ∃ ρo, (x.1, ℓ, ρo) ∈ leafInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0 := by
    intro ℓ hl
    rw [leavesFrom_eq_leafInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0] at hl
    obtain ⟨⟨o', ℓ', ρo⟩, he, he'⟩ := List.mem_map.mp hl
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    exact ⟨ρo, he⟩
  rcases varLetters_leaf _ 0 0 x v h with ⟨a, hl, h2⟩ | ⟨ls, j, hl, hj, h2⟩
  · obtain ⟨ρo, he⟩ := hmem hl
    have hw := getElem?_word (T := TL) (outLettersC P.X (Record.tws Cat K r) (CExpr.read a))
      (permLift (outPC TL P.X (Record.tws Cat K r) (CExpr.read a)) ρo) 0
    have hjl : (outLettersC P.X (Record.tws Cat K r) (CExpr.read a))[0]? = some a := rfl
    rw [hjl] at hw
    refine ⟨_, _, he, 0, Or.inr ⟨?_, hw⟩⟩
    obtain ⟨x1, x2⟩ := x
    simp only at h2
    subst h2
    rfl
  · obtain ⟨ρo, he⟩ := hmem hl
    have hw := getElem?_word (T := TL) (outLettersC P.X (Record.tws Cat K r) (CExpr.select ls))
      (permLift (outPC TL P.X (Record.tws Cat K r) (CExpr.select ls)) ρo) j
    have hjl : (outLettersC P.X (Record.tws Cat K r) (CExpr.select ls))[j]? = some ls[j] :=
      List.getElem?_eq_getElem hj
    rw [hjl] at hw
    refine ⟨_, _, he, j, Or.inr ⟨?_, hw⟩⟩
    obtain ⟨x1, x2⟩ := x
    simp only at h2
    subst h2
    simp [runTgt, hj]

/-- **A letter carrying a turn coordinate is a letter of a read cup, of a read cap or of a table**: the letter of
the target of a cup, or of the source of a cap, at the place of the coordinate in its turn slots; or a read letter of
a table at one of its turn slots. -/
theorem turnLetters_leaf {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
    (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) :
    ∀ (c : CExpr R.signature) (tb o : ℕ) (x : ℕ × ℕ) (k : ℕ), (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o →
      ∃ o' e tb', (o', e) ∈ leavesFrom c o ∧ tb ≤ tb' ∧
        ((∃ q i, e = .cup q ∧ i < (runTgt ws e o').length ∧ x = ((runTgt ws e o').getD i letDflt).1 ∧
            k = tb' + i) ∨
          (∃ q i, e = .cap q ∧ i < (runSrc ws e o').length ∧ x = ((runSrc ws e o').getD i letDflt).1 ∧
            k = tb' + i) ∨
          (∃ l s t p, e = .table l s t ∧ p ∈ tabTurns l s t ∧ x = (o', (portWordAt ws s).length + p.1) ∧
            k = tb' + p.2))
  | .comp f g, tb, o, x, k, h => by
      simp only [turnLetters, List.mem_append] at h
      have hl : leavesFrom (CExpr.comp f g) o = leavesFrom f o ++ leavesFrom g (o + leafCount f) := rfl
      rw [hl]
      rcases h with h | h
      · obtain ⟨o', e, tb', he, hle, hc⟩ := turnLetters_leaf X ws letterCup tabTurns f tb o x k h
        exact ⟨o', e, tb', List.mem_append_left _ he, hle, hc⟩
      · obtain ⟨o', e, tb', he, hle, hc⟩ := turnLetters_leaf X ws letterCup tabTurns g _ _ x k h
        exact ⟨o', e, tb', List.mem_append_right _ he, by omega, hc⟩
  | .tensor f g, tb, o, x, k, h => by
      simp only [turnLetters, List.mem_append] at h
      have hl : leavesFrom (CExpr.tensor f g) o = leavesFrom f o ++ leavesFrom g (o + leafCount f) := rfl
      rw [hl]
      rcases h with h | h
      · obtain ⟨o', e, tb', he, hle, hc⟩ := turnLetters_leaf X ws letterCup tabTurns f tb o x k h
        exact ⟨o', e, tb', List.mem_append_left _ he, hle, hc⟩
      · obtain ⟨o', e, tb', he, hle, hc⟩ := turnLetters_leaf X ws letterCup tabTurns g _ _ x k h
        exact ⟨o', e, tb', List.mem_append_right _ he, by omega, hc⟩
  | .cup q, tb, o, x, k, h => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨i, hi, rfl, rfl⟩ := h
      exact ⟨o, .cup q, tb, by simp [leavesFrom], le_rfl, Or.inl ⟨q, i, rfl, hi, rfl, rfl⟩⟩
  | .cap q, tb, o, x, k, h => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨i, hi, rfl, rfl⟩ := h
      exact ⟨o, .cap q, tb, by simp [leavesFrom], le_rfl, Or.inr (Or.inl ⟨q, i, rfl, hi, rfl, rfl⟩)⟩
  | .table l s t, tb, o, x, k, h => by
      simp only [turnLetters, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨p, hp, rfl, rfl⟩ := h
      exact ⟨o, .table l s t, tb, by simp [leavesFrom], le_rfl, Or.inr (Or.inr ⟨l, s, t, p, rfl, hp, rfl, rfl⟩)⟩
  | .occ _, _, _, _, _, h => by simp [turnLetters] at h
  | .read _, _, _, _, _, h => by simp [turnLetters] at h
  | .select _, _, _, _, _, h => by simp [turnLetters] at h
  | .identity _, _, _, _, _, h => by simp [turnLetters] at h

end SymPlGH.Paper.Section14Record
