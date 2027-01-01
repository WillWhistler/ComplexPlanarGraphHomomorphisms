module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopiesRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShare
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSteps
public import SymPlGH.Evaluation.Odd.Record.StrandSumBlind

/-!
# The turn tuple of the oracle as the flow of chains with share steps (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

A turn coordinate carried by a letter of an island entry is reached from the start found by the walk of the letter
(`islWalk`) along a chain whose transport follows the value of the chain found (`islWalk_follows`); so when the value
of the coordinate is that value, the coordinate has a chain at the values (`coord_of_islWalk`). When every turn
coordinate has a chain at the values, the turn tuple at the values is the flow of a family of chains with share steps
of the turn coordinates, and their starts are read unsummed when the letters of the readers are
(`flowTurnsS_of_coords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (sm : Fin R₀.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (pass : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Bool) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (slL dlL : ℕ → Bool)

/-- **A turn coordinate carried by a letter of an island entry has a chain at its value** (Lemma 14.47): when
the walk of the letter `k` of the island entry at the leaf `o` returns the variable `sv m` and the chain `s`, the
letter carries the coordinate `m`, its value is the value of the chain, the start reader `xs` of the coordinate has
the sort of the typed letters of the letters of the readers of `sv m` and its slot is named by the text tuple. -/
theorem coord_of_islWalk [RT.PrincipalReaders] (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      pass l s t j = true → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    (hshare : ∀ x x', ShareJoins sm X ws letterCup tabTurns c x x' → ∀ a,
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a →
        ∃ a', LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x' a' ∧ RT.letterSort a' = RT.letterSort a)
    (y : List (Fin d)) {kind : ℕ → LabShape RT.letters} {ps : List ℕ} {sv : ℕ → ℕ}
    {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))} (m : ℕ) {o : ℕ} {J : CExpr R₀.signature} {k : ℕ}
    {s : List (Option FlowStep × Bool)} (hJ : (o, J) ∈ leavesFrom c 0)
    (hk : ∀ l s' t, J = .table l s' t → slL l = false → dlL l = true →
      k < (portWordAt ws t).length ∧ pass l s' t k = true)
    (h : islWalk ws slL dlL c o J k = some (sv m, s))
    (hV : V m = listHom hτ.act hτ.mul (chainStepsVal T hτ code X ws c y s))
    (hturn : (islLetter ws o J k, m) ∈ turnLetters X ws letterCup tabTurns c 0 0)
    (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)) (hkind : kind (ps.getD (sv m) 0) = .reader xs)
    (hy : (y[sv m]?).map Fin.val = some is.val)
    (hsort : ∀ x₀ a, (x₀, sv m) ∈ varLetters c 0 0 → LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a →
      RT.letterSort a = RT.letterSort xs) :
    ∃ (x₀ x : ℕ × ℕ) (s' : List (Option FlowStep × Bool)) (xs' a a' : Fin RT.letters)
      (is' : Fin (RT.readerCount xs')), (x₀, sv m) ∈ varLetters c 0 0 ∧
      LetterChainS sm X ws letterCup (fun l s t j => pass l s t j = true) tabTurns c x₀ s' x ∧
      (x, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs' ∧
      (y[sv m]?).map Fin.val = some is'.val ∧ RT.letterSort a = RT.letterSort xs' ∧
      Follows (chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s') (V m) a a' := by
  obtain ⟨x₀, s', a, a', hv, hch, ha, hf⟩ := islWalk_follows T hτ code X ws sm letterCup pass tabTurns slL dlL c htyp
    hσ hdualL hds hcross hshare y hJ hk h
  exact ⟨x₀, islLetter ws o J k, s', xs, a, a', is, hv, hch, hturn, hkind, hy, hsort x₀ a hv ha, hV ▸ hf⟩

variable {T code X ws sm letterCup tabTurns} in
/-- **The turn tuple at the values is the flow of a family of chains with share steps with unsummed starts**
(Lemmas 14.46 and 14.47): `eq_flowTurnsS_of_coords`, the starts of the chains being read
unsummed when the letters of all readers are. -/
theorem flowTurnsS_of_coords [RT.PrincipalReaders] (hr : ∀ a, RT.readerCount a ≤ d)
    (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none)
    (c : CExpr R₀.signature) (hwc : wc.length = nTurns X ws letterCup c) (y t : List (Fin d)) {refOK : ℕ → Prop}
    (href : ∀ m, refOK m) (ht : TurnValuesAt refOK kind wc ps sv V lit y t)
    (hcoord : ∀ m < wc.length, ∃ (x₀ x : ℕ × ℕ) (s : List (Option FlowStep × Bool)) (xs a a' : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters c 0 0 ∧ LetterChainS sm X ws letterCup passes tabTurns c
          x₀ s x ∧
        (x, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
        (y[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s) (V m) a a')
    (hvar : ∀ x i, (x, i) ∈ varLetters c 0 0 → TgtUnsummed sm X ws c 0 x) :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool), ChainsOKS sm X ws letterCup passes tabTurns c Ch ∧
      StartsUnsummedS sm X ws letterCup c Ch ∧
      t = flowTurnsS T code act (inPC T X ws) (outPC T X ws) X ws letterCup 1 c Ch y := by
  obtain ⟨Ch, hCh, ht'⟩ := eq_flowTurnsS_of_coords (T := T) (code := code) (act := act) (inProgram := inPC T X ws)
    (outP := outPC T X ws) (sm := sm) hr passes tabTurns hlit 1 c hwc y t href ht hcoord
  exact ⟨Ch, hCh, fun k _ x hx => hvar x _ hx, ht'⟩

variable {X ws sm} in
/-- **The letters of the readers of the text variables are read unsummed** when the readers and the reader layers read
unsummed letters. -/
theorem tgtUnsummed_of_varLetters (c : CExpr R₀.signature)
    (hread : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → sm a = false)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, sm a = false) :
    ∀ x i, (x, i) ∈ varLetters c 0 0 → TgtUnsummed sm X ws c 0 x := by
  intro x i h
  rcases varLetters_leaf c 0 0 x i h with ⟨a, hl, h2⟩ | ⟨ls, j, hl, -, h2⟩
  · obtain ⟨x1, x2⟩ := x
    simp only at h2 hl
    subst h2
    exact tgtUnsummed_read (X := X) (ws := ws) (sm := sm) hl (hread _ a hl)
  · obtain ⟨x1, x2⟩ := x
    simp only at h2 hl
    subst h2
    exact tgtUnsummed_select (X := X) (ws := ws) (sm := sm) hl (hsel _ ls hl) j

variable {T code X ws sm letterCup tabTurns} in
open Classical in
/-- **The turn tuple at the values is the flow of chains with share steps when every coordinate is public or carried
by an island letter** (Lemmas 14.46 and 14.47): a coordinate either has a chain at its
value (`hpub`) or is carried by the letter `k` of an island entry whose walk returns its start and a chain of its
value (`coord_of_islWalk`, the walk passing the letters that `passes` passes). -/
theorem flowTurnsS_of_islCoords [RT.PrincipalReaders] (hr : ∀ a, RT.readerCount a ≤ d)
    (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      passes l s t j → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    (hshare : ∀ x x', ShareJoins sm X ws letterCup tabTurns c x x' → ∀ a,
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a →
        ∃ a', LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x' a' ∧ RT.letterSort a' = RT.letterSort a)
    {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ} {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none)
    (hwc : wc.length = nTurns X ws letterCup c) (y t : List (Fin d)) {refOK : ℕ → Prop}
    (href : ∀ m, refOK m) (ht : TurnValuesAt refOK kind wc ps sv V lit y t)
    (hcoord : ∀ m < wc.length,
      (∃ (x₀ x : ℕ × ℕ) (s : List (Option FlowStep × Bool)) (xs a a' : Fin RT.letters)
        (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters c 0 0 ∧
          LetterChainS sm X ws letterCup passes tabTurns c x₀ s x ∧
          (x, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
          (y[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
          Follows (chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s) (V m) a a') ∨
      ∃ (o : ℕ) (J : CExpr R₀.signature) (k : ℕ) (s : List (Option FlowStep × Bool)) (xs : Fin RT.letters)
        (is : Fin (RT.readerCount xs)), (o, J) ∈ leavesFrom c 0 ∧
        (∀ l s' t, J = .table l s' t → slL l = false → dlL l = true →
          k < (portWordAt ws t).length ∧ passes l s' t k) ∧
        islWalk ws slL dlL c o J k = some (sv m, s) ∧
        V m = listHom hτ.act hτ.mul (chainStepsVal T hτ code X ws c y s) ∧
        (islLetter ws o J k, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧
        ∀ x₀ a, (x₀, sv m) ∈ varLetters c 0 0 → LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a →
          RT.letterSort a = RT.letterSort xs)
    (hvar : ∀ x i, (x, i) ∈ varLetters c 0 0 → TgtUnsummed sm X ws c 0 x) :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool), ChainsOKS sm X ws letterCup passes tabTurns c Ch ∧
      StartsUnsummedS sm X ws letterCup c Ch ∧
      t = flowTurnsS T code act (inPC T X ws) (outPC T X ws) X ws letterCup 1 c Ch y := by
  have hpd : (fun l s t j => decide (passes l s t j) = true) = passes := by
    funext l s t j
    simp
  refine flowTurnsS_of_coords hr passes hlit c hwc y t href ht (fun m hm => ?_) hvar
  rcases hcoord m hm with hp | ⟨o, J, k, s, xs, is, hJ, hk, hw, hV, hturn, hkind, hy, hsort⟩
  · exact hp
  · have := coord_of_islWalk T hτ code X ws sm letterCup (fun l s t j => decide (passes l s t j)) tabTurns slL dlL c
      htyp hσ hdualL hds (fun o l s t j hJ hj hp => hcross o l s t j hJ hj (of_decide_eq_true hp)) hshare y m hJ
      (fun l s' t hJ' h1 h2 => ⟨(hk l s' t hJ' h1 h2).1, decide_eq_true (hk l s' t hJ' h1 h2).2⟩) hw hV hturn xs is
      hkind hy hsort
    rwa [hpd] at this

variable {X ws sm} in
/-- **An expression blind to the summed letters reads unsummed letters at its readers and its reader layers.** -/
theorem leaves_unsummed_of_sumBlindC {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} :
    ∀ (c : CExpr R₀.signature) (o : ℕ), CExpr.SumBlindC X ws carries isStrip sm c →
      (∀ o' a, (o', CExpr.read a) ∈ leavesFrom c o → sm a = false) ∧
        ∀ o' ls, (o', CExpr.select ls) ∈ leavesFrom c o → ∀ a ∈ ls, sm a = false
  | .comp f g, o, h => by
      obtain ⟨r1, s1⟩ := leaves_unsummed_of_sumBlindC f o h.1
      obtain ⟨r2, s2⟩ := leaves_unsummed_of_sumBlindC g (o + leafCount f) h.2.1
      refine ⟨fun o' a hm => ?_, fun o' ls hm => ?_⟩
      · rcases List.mem_append.mp hm with hm | hm
        · exact r1 o' a hm
        · exact r2 o' a hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact s1 o' ls hm
        · exact s2 o' ls hm
  | .tensor f g, o, h => by
      obtain ⟨r1, s1⟩ := leaves_unsummed_of_sumBlindC f o h.1
      obtain ⟨r2, s2⟩ := leaves_unsummed_of_sumBlindC g (o + leafCount f) h.2
      refine ⟨fun o' a hm => ?_, fun o' ls hm => ?_⟩
      · rcases List.mem_append.mp hm with hm | hm
        · exact r1 o' a hm
        · exact r2 o' a hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact s1 o' ls hm
        · exact s2 o' ls hm
  | .read b, o, h => ⟨fun o' a hm => by
        simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.read.injEq] at hm
        obtain ⟨-, rfl⟩ := hm; exact h,
      fun o' ls hm => by simp [leavesFrom] at hm⟩
  | .select bs, o, h => ⟨fun o' a hm => by simp [leavesFrom] at hm,
      fun o' ls hm => by
        simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.select.injEq] at hm
        obtain ⟨-, rfl⟩ := hm; exact h⟩
  | .occ _, o, _ | .identity _, o, _ | .table _ _ _, o, _ | .cup _, o, _ | .cap _, o, _ =>
      ⟨fun o' a hm => by simp [leavesFrom] at hm, fun o' ls hm => by simp [leavesFrom] at hm⟩

end SymPlGH.Paper.Section14Record
