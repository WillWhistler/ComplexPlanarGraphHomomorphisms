module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowPaths
public import SymPlGH.Paper.Section14RecordPlusEntryFlowChain
public import SymPlGH.Paper.Section14RecordPlusEntryValuesFollow

/-!
# The move along a path of the strand graph on the global slots (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

The move of a value along a path of framed links (`flowTransport`) follows, on the global slots, the product of
bijections that its links follow one after the other (`FollowsPath`, `follows_flowTransport`); a path made of two
paths follows the product of what they follow (`followsPath_append`, `flowTransport_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {RT : RecordDatum L}

/-- **A path whose links follow a list of bijections of the global slots**, letter after letter: the link `i` of the
path follows the `i`-th bijection from the typed letter reached so far to the next one. -/
def FollowsPath (Ls : List (FOrig × FOrig)) :
    List (ℕ × Bool) → List (Equiv.Perm (Σ s, Fin (RT.slots s))) → Fin RT.letters → Fin RT.letters → Prop
  | [], [], x, x' => x = x'
  | (i, dir) :: rest, Φ :: Φs, x, x' =>
      ∃ z, Follows (linkPerm (Ls.getD i (FOrig.dflt, FOrig.dflt)) dir) Φ x z ∧ FollowsPath Ls rest Φs z x'
  | _, _, _, _ => False

/-- **The move along a path follows the product of the bijections its links follow**, the first applied first. -/
theorem follows_flowTransport (Ls : List (FOrig × FOrig)) :
    ∀ (path : List (ℕ × Bool)) (Φs : List (Equiv.Perm (Σ s, Fin (RT.slots s)))) (x x' : Fin RT.letters),
      FollowsPath Ls path Φs x x' → Follows (flowTransport Ls path) Φs.reverse.prod x x'
  | [], [], x, x', h => by
      have h' : x = x' := h
      subst h'
      exact Follows.one x
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | (i, dir) :: rest, Φ :: Φs, x, x', h => by
      obtain ⟨z, hz, hr⟩ := h
      have := hz.mul (follows_flowTransport Ls rest Φs z x' hr)
      simpa [flowTransport, List.reverse_cons, List.prod_append] using this

theorem flowTransport_append (Ls : List (FOrig × FOrig)) :
    ∀ (p q : List (ℕ × Bool)), flowTransport Ls (p ++ q) = flowTransport Ls q * flowTransport Ls p
  | [], q => by simp [flowTransport]
  | (i, dir) :: p, q => by
      simp only [List.cons_append, flowTransport, flowTransport_append Ls p q, mul_assoc]

theorem followsPath_append (Ls : List (FOrig × FOrig)) :
    ∀ (p q : List (ℕ × Bool)) (Φs Ψs : List (Equiv.Perm (Σ s, Fin (RT.slots s)))) (x y z : Fin RT.letters),
      FollowsPath Ls p Φs x y → FollowsPath Ls q Ψs y z → FollowsPath Ls (p ++ q) (Φs ++ Ψs) x z
  | [], q, [], Ψs, x, y, z, h, h' => by
      have e : x = y := h
      subst e
      exact h'
  | [], _, _ :: _, _, _, _, _, h, _ => h.elim
  | _ :: _, _, [], _, _, _, _, h, _ => h.elim
  | (i, dir) :: p, q, Φ :: Φs, Ψs, x, y, z, h, h' => by
      obtain ⟨w, hw, hr⟩ := h
      exact ⟨w, hw, followsPath_append Ls p q Φs Ψs w y z hr h'⟩

/-- **Paths compose in the strand graph.** -/
theorem flowPathOK_append (S : List (PosSrc × PosSrc)) :
    ∀ (p q : List (ℕ × Bool)) (a b c : PosSrc), FlowPathOK S a p b → FlowPathOK S b q c → FlowPathOK S a (p ++ q) c
  | [], q, a, b, c, h, h' => by
      have e : a = b := h
      subst e
      exact h'
  | (i, dir) :: p, q, a, b, c, h, h' => by
      obtain ⟨l, hl, hd⟩ := h
      refine ⟨l, hl, ?_⟩
      cases dir with
      | true => exact ⟨hd.1, flowPathOK_append S p q _ b c hd.2 h'⟩
      | false => exact ⟨hd.1, flowPathOK_append S p q _ b c hd.2 h'⟩

/-! ## The move of an input letter of the first arm of a tensor product -/

section Arm

variable {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)

/-- **The typed letter of a letter of a typed word** is the letter at the lift after the letters before it. -/
theorem getElem?_word : ∀ (u : List (Fin R₀.letters)) (l : H) (j : ℕ),
    (T.word u l)[j]? = (u[j]?).map fun a => T.lo (wordPerm T.σ (u.take j) * l) a
  | [], _, _ => rfl
  | a :: u, l, 0 => by simp [LiftedLetters.word, wordPerm]
  | a :: u, l, j + 1 => by
      simp only [LiftedLetters.word, List.getElem?_cons_succ, List.take_succ_cons, wordPerm, mul_assoc]
      exact getElem?_word u (T.σ a * l) j

variable {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The move of an input letter of the first arm** is the move of the top label of the second arm at the typed letter
of the input letter at its lift. -/
theorem armMove_eq (f g : CExpr R₀.signature) (ρ : H) (y : List (Fin d)) (vb j : ℕ) {a : Fin R₀.letters}
    (ha : (inLettersC X ws f)[j]? = some a) :
    armMove T code act inProgram outP X ws f g ρ y vb j =
      moveAtEquiv (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
        (T.lo (wordPerm T.σ ((inLettersC X ws f).take j) * permLift (inProgram f) (permLift (outP g) ρ)) a) := by
  unfold armMove
  rw [getElem?_word, ha]
  rfl

/-- **The move of an input letter of the first arm follows the slot permutation of the top label of the second arm**
at the typed letter of the input letter. -/
theorem follows_armMove [RT.PrincipalReaders] (f g : CExpr R₀.signature) (ρ : H) (y : List (Fin d)) (vb j : ℕ)
    {a : Fin R₀.letters} (ha : (inLettersC X ws f)[j]? = some a) :
    Follows (armMove T code act inProgram outP X ws f g ρ y vb j)
      (RT.slotSigma (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ))
      (T.lo (wordPerm T.σ ((inLettersC X ws f).take j) * permLift (inProgram f) (permLift (outP g) ρ)) a)
      (T.lo (wordPerm T.σ ((inLettersC X ws f).take j) * permLift (inProgram f) (permLift (outP g) ρ)) a) := by
  rw [armMove_eq T code act inProgram outP X ws f g ρ y vb j ha]
  exact follows_moveAtEquiv _ _

end Arm

/-! ## A list of moves at the lifts of one letter as a pair of `G ⋊ H` -/

section MovesPair

variable {R₀ : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters RT R₀.letters H}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ)

/-- **The pair of a list of moves of one letter at its lifts** (Lemma 14.47): the letter at the lift `l₀`,
moved by `G` at its typed letter at the lift `l`, is the pair `(G, l⁻¹ l₀)` (the change of lift, then the move); the
pairs of the moves compose, the first applied first. -/
def movesPair (l₀ : H) : List (RT.Perms × H) → RT.Perms ⋊[actHom hτ.act hτ.mul] H
  | [] => 1
  | m :: ms => movesPair m.2 ms * ⟨m.1, m.2⁻¹ * l₀⟩

/-- The lift reached by a list of moves. -/
def movesEnd (l₀ : H) : List (RT.Perms × H) → H
  | [] => l₀
  | m :: ms => movesEnd m.2 ms

/-- **The moves of a letter at its lifts follow the list of their pair**, from its typed letter at the first lift to its
typed letter at the last. -/
theorem follows_movesPair [RT.PrincipalReaders] (a : Fin R₀.letters) :
    ∀ (l₀ : H) (ms : List (RT.Perms × H)),
      Follows (movesPerm (ms.map fun m => (m.1, some (T.lo m.2 a)))) (listHom hτ.act hτ.mul (movesPair hτ l₀ ms))
        (T.lo l₀ a) (T.lo (movesEnd l₀ ms) a)
  | l₀, [] => by
      simp only [List.map_nil, movesPerm, movesPair, map_one, movesEnd]
      exact Follows.one _
  | l₀, m :: ms => by
      have h₁ := follows_listHom hτ (⟨m.1, m.2⁻¹ * l₀⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H) l₀ a
      have hl : l₀ * (m.2⁻¹ * l₀)⁻¹ = m.2 := by group
      simp only [hl] at h₁
      have h₂ := follows_movesPair a m.2 ms
      have h := h₁.mul h₂
      simp only [List.map_cons, movesPerm, movesPair, map_mul, movesEnd]
      exact h

/-- **The pair of a list of moves does not change when all its lifts are multiplied on the left by one element**: the
letters of a block, whose lifts differ by the lifts of the letters before them, have one pair. -/
theorem movesPair_mul_left (s : H) : ∀ (l₀ : H) (ms : List (RT.Perms × H)),
    movesPair hτ (s * l₀) (ms.map fun m => (m.1, s * m.2)) = movesPair hτ l₀ ms
  | _, [] => rfl
  | l₀, m :: ms => by
      simp only [List.map_cons, movesPair, movesPair_mul_left s m.2 ms]
      congr 2
      group

end MovesPair

/-! ## The moves of an input letter with their lifts -/

section SrcLifts

variable {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The moves of the input letter `j` of an expression with their lifts** (`srcMoves`): the top label and the lift of
the letter at every first arm it enters, outermost first. -/
def srcMovesL : H → CExpr R₀.signature → ℕ → List (Fin d) → ℕ → List (RT.Perms × H)
  | ρ, .comp f _, vb, y, j => srcMovesL ρ f vb y j
  | ρ, .tensor f g, vb, y, j =>
      if j < inLen ws f then
        (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ,
          wordPerm T.σ ((inLettersC X ws f).take j) * permLift (inProgram f) (permLift (outP g) ρ)) ::
          srcMovesL (permLift (outP g) ρ) f vb y j
      else srcMovesL ρ g (vb + nVars f) y (j - inLen ws f)
  | _, _, _, _, _ => []

/-- **The moves of an input letter are the moves of its letter at their lifts.** -/
theorem srcMoves_eq_lifts : ∀ (ρ : H) (c : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) (j : ℕ)
    {a : Fin R₀.letters}, (inLettersC X ws c)[j]? = some a →
    srcMoves T code act inProgram outP X ws ρ c vb y j =
      (srcMovesL T code act inProgram outP X ws ρ c vb y j).map fun m => (m.1, some (T.lo m.2 a))
  | ρ, .comp f _, vb, y, j, a, ha => srcMoves_eq_lifts ρ f vb y j ha
  | ρ, .tensor f g, vb, y, j, a, ha => by
      have hlf : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
      by_cases hj : j < inLen ws f
      · have ha' : (inLettersC X ws f)[j]? = some a := by
          change (inLettersC X ws f ++ inLettersC X ws g)[j]? = some a at ha
          rwa [List.getElem?_append_left (by omega)] at ha
        simp only [srcMoves, srcMovesL, hj, ite_true, List.map_cons]
        rw [getElem?_word, ha', srcMoves_eq_lifts _ f vb y j ha']
        rfl
      · have ha' : (inLettersC X ws g)[j - inLen ws f]? = some a := by
          change (inLettersC X ws f ++ inLettersC X ws g)[j]? = some a at ha
          rwa [List.getElem?_append_right (by omega), hlf] at ha
        simp only [srcMoves, srcMovesL, hj, ite_false]
        exact srcMoves_eq_lifts ρ g _ y _ ha'
  | _, .occ _, _, _, _, _, _ => rfl
  | _, .read _, _, _, _, _, _ => rfl
  | _, .select _, _, _, _, _, _ => rfl
  | _, .identity _, _, _, _, _, _ => rfl
  | _, .cup _, _, _, _, _, _ => rfl
  | _, .cap _, _, _, _, _, _ => rfl
  | _, .table _ _ _, _, _, _, _, _ => rfl

variable {X ws} in
/-- **Two input letters sent into the same arm by every tensor product** of an expression. -/
def SameBranch : CExpr R₀.signature → ℕ → ℕ → Prop
  | .comp f _, j, j' => SameBranch f j j'
  | .tensor f g, j, j' => (j < inLen ws f ∧ j' < inLen ws f ∧ SameBranch f j j') ∨
      (inLen ws f ≤ j ∧ inLen ws f ≤ j' ∧ SameBranch g (j - inLen ws f) (j' - inLen ws f))
  | _, _, _ => True

theorem SameBranch.symm : ∀ (c : CExpr R₀.signature) {j j' : ℕ}, SameBranch (ws := ws) c j j' →
    SameBranch (ws := ws) c j' j
  | .comp f _, _, _, h => SameBranch.symm f h
  | .tensor f g, _, _, h => by
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h2, h1, SameBranch.symm f h3⟩
      · exact Or.inr ⟨h2, h1, SameBranch.symm g h3⟩
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .table _ _ _, _, _, _ => trivial

/-- **The letters of a block are moved at lifts that differ by one element on the left** (Lemma 14.47): two
input letters `j₀` and `j₀ + p` of an expression that every tensor product sends into the same arm have the same top
labels, and the lifts of the second are those of the first multiplied on the left by the permutation of the `p`
letters from the first. -/
theorem srcMovesL_shift : ∀ (ρ : H) (c : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) (j₀ p : ℕ),
    SameBranch (ws := ws) c j₀ (j₀ + p) →
    srcMovesL T code act inProgram outP X ws ρ c vb y (j₀ + p) =
      (srcMovesL T code act inProgram outP X ws ρ c vb y j₀).map
        fun m => (m.1, wordPerm T.σ (((inLettersC X ws c).drop j₀).take p) * m.2)
  | ρ, .comp f _, vb, y, j₀, p, h => srcMovesL_shift ρ f vb y j₀ p h
  | ρ, .tensor f g, vb, y, j₀, p, h => by
      have hlf : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
      rcases h with ⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩
      · have e : ((inLettersC X ws f ++ inLettersC X ws g).drop j₀).take p = ((inLettersC X ws f).drop j₀).take p := by
          rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
        simp only [srcMovesL, h1, h2, ite_true, List.map_cons]
        rw [show inLettersC X ws (.tensor f g) = inLettersC X ws f ++ inLettersC X ws g from rfl, e,
          srcMovesL_shift _ f vb y j₀ p hb]
        congr 2
        rw [List.take_add, wordPerm_append, mul_assoc]
      · have e : ((inLettersC X ws f ++ inLettersC X ws g).drop j₀).take p =
            ((inLettersC X ws g).drop (j₀ - inLen ws f)).take p := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlf]
        have hp : j₀ + p - inLen ws f = j₀ - inLen ws f + p := by omega
        rw [hp] at hb
        simp only [srcMovesL, show ¬ j₀ < inLen ws f by omega, show ¬ j₀ + p < inLen ws f by omega, ite_false]
        rw [show inLettersC X ws (.tensor f g) = inLettersC X ws f ++ inLettersC X ws g from rfl, e, hp]
        exact srcMovesL_shift ρ g _ y _ p hb
  | _, .occ _, _, _, _, _, _ => rfl
  | _, .read _, _, _, _, _, _ => rfl
  | _, .select _, _, _, _, _, _ => rfl
  | _, .identity _, _, _, _, _, _ => rfl
  | _, .cup _, _, _, _, _, _ => rfl
  | _, .cap _, _, _, _, _, _ => rfl
  | _, .table _ _ _, _, _, _, _, _ => rfl

/-- **Two input letters read by the same leaf are sent into the same arm by every tensor product.** -/
theorem sameBranch_of_leaf : ∀ (c : CExpr R₀.signature) (o j j' : ℕ), j < inLen ws c → j' < inLen ws c →
    ((runSrc ws c o)[j]?).map (fun p => p.1.1) = ((runSrc ws c o)[j']?).map (fun p => p.1.1) →
    SameBranch (ws := ws) c j j'
  | .comp f _, o, j, j', hj, hj', h => sameBranch_of_leaf f o j j' hj hj' h
  | .tensor f g, o, j, j', hj, hj', h => by
      have hlf := length_runSrc (R := R₀) ws f o
      have hlen : inLen ws (CExpr.tensor (S := R₀.signature) f g) = inLen ws f + inLen ws g := rfl
      have hlg := length_runSrc (R := R₀) ws g (o + leafCount f)
      simp only [runSrc] at h
      by_cases h1 : j < inLen ws f <;> by_cases h2 : j' < inLen ws f
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at h
        exact Or.inl ⟨h1, h2, sameBranch_of_leaf f o j j' h1 h2 h⟩
      · exfalso
        rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have r1 := runSrc_range (R := R₀) ws f o _ (List.getElem_mem (l := runSrc ws f o) (n := j) (by omega))
        have r2 := runSrc_range (R := R₀) ws g (o + leafCount f) _
          (List.getElem_mem (l := runSrc ws g (o + leafCount f)) (n := j' - (runSrc ws f o).length) (by omega))
        omega
      · exfalso
        rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have r1 := runSrc_range (R := R₀) ws f o _ (List.getElem_mem (l := runSrc ws f o) (n := j') (by omega))
        have r2 := runSrc_range (R := R₀) ws g (o + leafCount f) _
          (List.getElem_mem (l := runSrc ws g (o + leafCount f)) (n := j - (runSrc ws f o).length) (by omega))
        omega
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlf] at h
        exact Or.inr ⟨by omega, by omega,
          sameBranch_of_leaf g (o + leafCount f) (j - inLen ws f) (j' - inLen ws f) (by omega) (by omega) h⟩
  | .occ _, _, _, _, _, _, _ => trivial
  | .read _, _, _, _, _, _, _ => trivial
  | .select _, _, _, _, _, _, _ => trivial
  | .identity _, _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _, _ => trivial
  | .cap _, _, _, _, _, _, _ => trivial
  | .table _ _ _, _, _, _, _, _, _ => trivial

end SrcLifts

/-! ## The pair of a band -/

section BandPair

variable {R₀ : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters RT R₀.letters H}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The pair of the input letter `j` of an expression** entering it at the left lift `l` of its input: its moves
at its lifts from its lift `wordPerm (letters before it) · l` (`movesPair`). -/
def srcPair (ρ l : H) (c : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) (j : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] H :=
  movesPair hτ (wordPerm T.σ ((inLettersC X ws c).take j) * l) (srcMovesL T code act inProgram outP X ws ρ c vb y j)

/-- **Two input letters sent into the same arm by every tensor product have the same pair** (Lemma 14.47: the
bijection of a band is one for all the letters of a block). -/
theorem srcPair_eq (ρ l : H) (c : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) {j j' : ℕ}
    (hb : SameBranch (ws := ws) c j j') :
    srcPair hτ code inProgram outP X ws ρ l c vb y j = srcPair hτ code inProgram outP X ws ρ l c vb y j' := by
  have key : ∀ (j p : ℕ), SameBranch (ws := ws) c j (j + p) →
      srcPair hτ code inProgram outP X ws ρ l c vb y (j + p) = srcPair hτ code inProgram outP X ws ρ l c vb y j := by
    intro j p h
    unfold srcPair
    rw [srcMovesL_shift T code act inProgram outP X ws ρ c vb y j p h, List.take_add, wordPerm_append, mul_assoc]
    exact movesPair_mul_left hτ _ _ _
  rcases le_total j j' with hjj | hjj
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hjj
    exact (key j p hb).symm
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hjj
    exact key j' p (SameBranch.symm ws c hb)

end BandPair

end SymPlGH.Paper.Section14Record
