module

public import SymPlGH.Paper.Section14RecordZstarGateSound
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleChains

/-!
# The turn slots of the oracle name the letters carrying them (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At a turn tuple at the values of the group words (`TurnValuesAt`), a coordinate `m` carried by a letter `x` and reached
from the reader of its start variable `sv m` by a chain whose transport follows the value of the coordinate has at
`x` the name `slotVal t m` (`namedAt_of_follows`). When every letter carrying turn slots is reached so, from a public
chain or from the walk of an island letter (`coord_of_islWalk`), the turn slots are names of the letters carrying them
(`turnsNamed_of_carrierCoords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Value

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {sm : Fin R₀.letters → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The value of a coordinate at the values of the group words is the transport of a chain following it**: at a
turn tuple at the values, a coordinate `m` without explicit slot, read at its reference slot, whose value the
transport `φ` follows from a letter of the sort of the reader of its start variable carries `φ` of the slot of that
variable. -/
theorem slotVal_of_follows [RT.PrincipalReaders] {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ} {sv : ℕ → ℕ}
    {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))} {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))}
    {refOK : ℕ → Prop} {y t : List (Fin d)} (ht : TurnValuesAt refOK kind wc ps sv V lit y t) {m : ℕ}
    (hm : m < wc.length) (hlit : lit m = none) (href : refOK m) {φ : Equiv.Perm ℕ} {xs a a' : Fin RT.letters}
    {is : Fin (RT.readerCount xs)} (hkind : kind (ps.getD (sv m) 0) = .reader xs)
    (hy : (y[sv m]?).map Fin.val = some is.val) (hsa : RT.letterSort a = RT.letterSort xs)
    (hf : Follows φ (V m) a a') : slotVal t m = φ (slotVal y (sv m)) := by
  obtain ⟨u, x, i, hu, hui, -, hval⟩ := ht.2 m hm
  obtain ⟨xs', is', hk', hy', hv⟩ := hval hlit href
  have hxs : xs' = xs := LabShape.reader.inj (hk'.symm.trans hkind)
  subst hxs
  have his : is' = is := Fin.ext (Option.some.inj (hy'.symm.trans hy))
  subst his
  have hf' : Follows φ (V m) xs' a' := hf.congr_sort hsa rfl
  have hisl : (is' : ℕ) < RT.slots (RT.letterSort xs') := (RT.readerCount_eq_slots xs') ▸ is'.isLt
  obtain ⟨hlt, e⟩ := hf' is' hisl
  have hrs : RT.readerSlot xs' is' = ⟨is', hisl⟩ := Fin.ext (RT.readerSlot_val xs' is')
  rw [hrs, e] at hv
  have h2 := congrArg (fun q : (Σ s, Fin (RT.slots s)) => (q.2 : ℕ)) hv
  simp only [RecordDatum.readerSlot_val] at h2
  have hsy : slotVal y (sv m) = is' := by
    unfold slotVal
    rcases h : y[sv m]? with _ | b
    · rw [h] at hy'
      cases hy'
    · rw [h] at hy'
      simp only [Option.map_some, Option.some.injEq] at hy'
      simp [hy']
  have hst : slotVal t m = u := by
    unfold slotVal
    rw [hu]
    rfl
  rw [hst, hsy, hui, h2]

/-- **A coordinate reached by a chain following its value names the letter carrying it** (Lemma 14.47). -/
theorem namedAt_of_follows [RT.PrincipalReaders] (ρ : H) (c : CExpr R₀.signature) {kind : ℕ → LabShape RT.letters}
    {wc ps : List ℕ} {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} {refOK : ℕ → Prop} {y t : List (Fin d)}
    (ht : TurnValuesAt refOK kind wc ps sv V lit y t) {m : ℕ} (hm : m < wc.length) (hlit : lit m = none)
    (href : refOK m) {x₀ x : ℕ × ℕ} {s : List (Option FlowStep × Bool)} {xs a a' : Fin RT.letters}
    {is : Fin (RT.readerCount xs)} (hv : (x₀, sv m) ∈ varLetters c 0 0)
    (hch : LetterChainS sm X ws letterCup passes tabTurns c x₀ s x) (hkind : kind (ps.getD (sv m) 0) = .reader xs)
    (hy : (y[sv m]?).map Fin.val = some is.val) (hsa : RT.letterSort a = RT.letterSort xs)
    (hf : Follows (chainTransportS T code act inProgram outP X ws ρ c y s) (V m) a a') :
    NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c ρ y x (slotVal t m) :=
  ⟨x₀, sv m, s, hv, hch, slotVal_of_follows ht hm hlit href hkind hy hsa hf⟩

end Value

section Carriers

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (sm : Fin R₀.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) (slL dlL : ℕ → Bool)

open Classical in
/-- **The turn slots of the oracle are names of the letters carrying them** (Lemmas 14.46 and
14.47): at a turn tuple at the values of the group words without explicit slots, every reference slot read,
when every letter `x` carrying a turn coordinate `m` and turn slots is reached, at a coordinate of the oracle, either
from the reader of the start variable `sv m` by a chain whose transport follows the value of the coordinate, or as
the letter `k` of an island entry whose walk returns `sv m` and a chain of the value of the coordinate. -/
theorem turnsNamed_of_carrierCoords [RT.PrincipalReaders] (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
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
    (y t : List (Fin d)) {refOK : ℕ → Prop} (href : ∀ m, refOK m) (ht : TurnValuesAt refOK kind wc ps sv V lit y t)
    (hcoord : ∀ x m, (x, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x →
      m < wc.length ∧
      ((∃ (x₀ : ℕ × ℕ) (s : List (Option FlowStep × Bool)) (xs a a' : Fin RT.letters)
        (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters c 0 0 ∧
          LetterChainS sm X ws letterCup passes tabTurns c x₀ s x ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
          (y[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
          Follows (chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s) (V m) a a') ∨
      ∃ (o : ℕ) (J : CExpr R₀.signature) (k : ℕ) (s : List (Option FlowStep × Bool)) (xs : Fin RT.letters)
        (is : Fin (RT.readerCount xs)), (o, J) ∈ leavesFrom c 0 ∧ islLetter ws o J k = x ∧
        (∀ l s' t, J = .table l s' t → slL l = false → dlL l = true →
          k < (portWordAt ws t).length ∧ passes l s' t k) ∧
        islWalk ws slL dlL c o J k = some (sv m, s) ∧
        V m = listHom hτ.act hτ.mul (chainStepsVal T hτ code X ws c y s) ∧
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧
        ∀ x₀ a, (x₀, sv m) ∈ varLetters c 0 0 → LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a →
          RT.letterSort a = RT.letterSort xs)) :
    TurnsNamed T sm code act (inPC T X ws) (outPC T X ws) X ws letterCup passes tabTurns c 1 y t := by
  intro x m hx hcar
  obtain ⟨hm, hp | ⟨o, J, k, s, xs, is, hJ, hxk, hk, hw, hV, hkind, hy, hsort⟩⟩ := hcoord x m hx hcar
  · obtain ⟨x₀, s, xs, a, a', is, hv, hch, hkind, hy, hsa, hf⟩ := hp
    exact namedAt_of_follows 1 c ht hm (hlit m) (href m) hv hch hkind hy hsa hf
  · subst hxk
    have hpd : (fun l s t j => decide (passes l s t j) = true) = passes := by
      funext l s t j
      simp
    obtain ⟨x₀, s', a, a', hv, hch, ha, hf⟩ := islWalk_follows T hτ code X ws sm letterCup
      (fun l s t j => decide (passes l s t j)) tabTurns slL dlL c htyp hσ hdualL hds
      (fun o l s t j hJ hj hp => hcross o l s t j hJ hj (of_decide_eq_true hp)) hshare y hJ
      (fun l s' t hJ' h1 h2 => ⟨(hk l s' t hJ' h1 h2).1, decide_eq_true (hk l s' t hJ' h1 h2).2⟩) hw
    rw [hpd] at hch
    rw [← hV] at hf
    exact namedAt_of_follows 1 c ht hm (hlit m) (href m) hv hch hkind hy (hsort x₀ a hv ha) hf

end Carriers

end SymPlGH.Paper.Section14Record
