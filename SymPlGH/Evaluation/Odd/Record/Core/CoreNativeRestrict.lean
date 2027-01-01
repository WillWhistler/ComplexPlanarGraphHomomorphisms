module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.WordClassesRestrict

/-!
# The facts of the pair test at the visible classes of the reached pairs

Lemma 14.36 (the word tables run over the blocks with their pair in `C_0`; only the classes of reached
pairs enter), Lemma 14.36, read in Section 14.

The facts of the pair test (`CoreNative`) use the classes only through the constancy of the supports on a class. Two
pairs with one restricted class have one class (`WordClasses.restrict_classOf_eq_of`), so the facts at the classes give
the facts at the classes of the pairs satisfying a predicate (`CoreNative.of_cls`, `CoreNative.restrict`), in
particular at the visible classes of the reached pairs (`CoreNative.visibleReached`), the classes of the word tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

section Restrict

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type}
  [Group H] {T : LiftedLetters R n H} {M : MoritaLines R laws} {VC : WordClasses T M} {p : H → Fin M.blocks → Prop}
  {hconst : ∀ l c l' c', VC.classOf l c = VC.classOf l' c' → (VC.classOf l c).isSome → p l c → p l' c'}
  {hclosed : ∀ (a : Fin n) (l : H) (i : Fin (R.readerCount (T.lo l a))), M.isLine (T.lo l a) →
    ∀ c d : Fin M.blocks, p (T.σ a * l) c → M.leftOf [⟨T.lo l a, i⟩] c = some d → p l d}

/-- **Two pairs with one restricted class have one class.** -/
theorem WordClasses.restrict_classOf_eq_of {l : H} {c c' : Fin M.blocks}
    (h : (VC.restrict hconst hclosed).classOf l c = (VC.restrict hconst hclosed).classOf l c')
    (hs : ((VC.restrict hconst hclosed).classOf l c).isSome) :
    VC.classOf l c = VC.classOf l c' ∧ (VC.classOf l c).isSome := by
  by_cases hp : p l c
  · by_cases hp' : p l c'
    · rw [WordClasses.restrict_classOf (hconst := hconst) (hclosed := hclosed) hp,
        WordClasses.restrict_classOf (hconst := hconst) (hclosed := hclosed) hp'] at h
      rw [WordClasses.restrict_classOf (hconst := hconst) (hclosed := hclosed) hp] at hs
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨K, hK, hKx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨K', hK', hKx'⟩ := Option.bind_eq_some_iff.mp (h ▸ hx)
      rw [hK, hK', WordClasses.restrictCode_inj VC p hKx hKx']
      exact ⟨rfl, rfl⟩
    · rw [WordClasses.restrict_classOf_of_not (hconst := hconst) (hclosed := hclosed) hp'] at h
      rw [h] at hs
      exact absurd hs (by simp)
  · rw [WordClasses.restrict_classOf_of_not (hconst := hconst) (hclosed := hclosed) hp] at hs
    exact absurd hs (by simp)

end Restrict

section Native

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop}
  {localL stripL leafL : ℕ → Bool} {carries : Fin S.coupons → Bool} {op : Fin q → Fin q → Fin q → Fin q}
  {colMap : CoreVisit.Of Wk → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
  {dg : CoreVisit.Of Wk → (Fin N → Fin q) → Prop} {u₀ : CoreVisit.Of Wk}

/-- **The facts of the pair test pass to finer classes**: to classes `cls'` such that two blocks with one class of
`cls'` have one class of `cls`. -/
theorem CoreNative.of_cls {nC nC' : ℕ} {cls : H → Fin M.blocks → Option (Fin nC)}
    {cls' : H → Fin M.blocks → Option (Fin nC')}
    (hcls : ∀ ρ b b', cls' ρ b = cls' ρ b' → (cls' ρ b).isSome → cls ρ b = cls ρ b' ∧ (cls ρ b).isSome)
    (Hn : CoreNative Wk Ev ok D localL stripL leafL carries op cls colMap dg u₀) :
    CoreNative Wk Ev ok D localL stripL leafL carries op cls' colMap dg u₀ :=
  ⟨Hn.closed, Hn.congruent, fun v hv b b' h hs => (hcls _ b b' h hs).elim (Hn.classConst v hv b b'), Hn.childKind,
    Hn.strip⟩

variable {T : LiftedLetters R n H}

/-- **The facts of the pair test at the classes of the pairs satisfying a predicate** (Lemma 14.36). -/
theorem CoreNative.restrict {VC : WordClasses T M} {p : H → Fin M.blocks → Prop}
    {hconst : ∀ l c l' c', VC.classOf l c = VC.classOf l' c' → (VC.classOf l c).isSome → p l c → p l' c'}
    {hclosed : ∀ (a : Fin n) (l : H) (i : Fin (R.readerCount (T.lo l a))), M.isLine (T.lo l a) →
      ∀ c d : Fin M.blocks, p (T.σ a * l) c → M.leftOf [⟨T.lo l a, i⟩] c = some d → p l d}
    (Hn : CoreNative Wk Ev ok D localL stripL leafL carries op VC.classOf colMap dg u₀) :
    CoreNative Wk Ev ok D localL stripL leafL carries op (VC.restrict hconst hclosed).classOf colMap dg u₀ :=
  CoreNative.of_cls (cls := VC.classOf)
    (fun _ _ _ h hs => WordClasses.restrict_classOf_eq_of (hconst := hconst) (hclosed := hclosed) h hs) Hn

/-- **The facts of the pair test at the visible classes of the reached pairs** (Lemma 14.36; Section 14): the classes of
the word tables. -/
theorem CoreNative.visibleReached {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
    {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readersK : Fin n → ℕ}
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readersK a) {act : H → R.Perms → R.Perms} [Finite H]
    (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n} (hL : T.TotalLines M dual)
    (Hn : CoreNative Wk Ev ok D localL stripL leafL carries op
      (fun ρ b => (K.visibleClasses readersK hreaders M hA hT hL).classOf ρ b) colMap dg u₀) :
    CoreNative Wk Ev ok D localL stripL leafL carries op
      (K.visibleReached readersK hreaders M hA hT hL).classOf colMap dg u₀ :=
  CoreNative.restrict Hn

end Native

end SymPlGH.Evaluation.Odd.Record
