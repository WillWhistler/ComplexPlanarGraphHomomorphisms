module

public import SymPlGH.Even.Direct.Bigon.BigonSweepJunction

/-!
# The sweep of one host interval keeps the value

See Lemma 14.9. By induction on the length of the interval, every step of the
sweep (`sweepState_afterJ_next`, `sweepState_pass_next`, `sweepState_beforeJ_next`: a slide is followed by the junction
after its visit) keeps the value and gives a state of the sweep on a shorter interval: the sweep of an interval of a
state ends in a state with an empty interval, the two corners of the face adjacent on one host ribbon.

* `ReplayTable.SweepState.mono`, `shiftPath_length`, `ReplayTable.sweep_spec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Shifting a path keeps its length. -/
theorem shiftPath_length (a h : ℕ) : ∀ fs : List FringeLeaf, (shiftPath a h fs).length = fs.length
  | [] => rfl
  | [_] => rfl
  | _ :: g :: rest => by simp only [shiftPath,List.length_cons]; rw [shiftPath_length g.hostIn h (g :: rest)]; rfl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A sweep state holds for any later step bound. -/
theorem SweepState.mono {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k k' : ℕ} {X : List MacroVertex} (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X) (le : k ≤ k') :
    T.SweepState m s U V uIn uOut vIn fs base e₀ k' X :=
  ⟨St.wf,St.nodes,St.path,St.wordsU,St.wordsV,St.hosts,St.leafHosts,St.leaves,St.nd,St.others,
    fun e he => (St.fresh e he).imp_right fun ⟨k'',j,hk,h⟩ => ⟨k'',j,lt_of_lt_of_le hk le,h⟩,St.empty⟩

/-- Passing a leaf over the empty rest leaves it unchanged. -/
theorem passedLeaf_nil (f : FringeLeaf) (g B B' : ℕ) : passedLeaf [] f g B B' f.hostOut = f := by
  cases f; simp [passedLeaf,passLinks,passIn]

/-- **The state after the pass of the first leaf** (Lemma 14.9): a state of the sweep at the step `k + 1` on the
renamed rest of the interval followed by the passed leaf; when the rest is empty the pass changes nothing. -/
theorem sweepState_passOpt_next (m : Macro) (s : Bool) (U V : SlideSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = !s)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∃ X₁, T.SweepState (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) s U V uIn f.hostIn vIn
      (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
        [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]) base e₀ (k+1) X₁ := by
  by_cases ne : rest = []
  · subst ne
    have hv : vIn = f.hostOut := St.path.2
    subst hv
    have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut f.hostOut
        (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by simp [passOpt]
    rw [p0,passedLeaf_nil f _ _ _]
    simp only [List.map_nil,shiftPath,List.nil_append]
    exact ⟨X,St.mono T (Nat.le_succ k)⟩
  · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
        (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
        T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
          (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
      simp only [passOpt,ne,↓reduceIte]
    rw [p0]
    exact ⟨_,T.sweepState_pass_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf ne mates⟩

/-- **The sweep keeps the value** (Lemma 14.9): from a state of the sweep, the sweep of the interval keeps the value and
ends in a state of the sweep with an empty interval. -/
theorem sweep_spec (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X →
      macroDenote T.alphabet m = macroDenote T.alphabet (T.sweep s base e₀ n k fs m U V uIn vIn) ∧
      ∃ (U' V' : SlideSide) (w k' : ℕ) (X' : List MacroVertex),
        T.SweepState (T.sweep s base e₀ n k fs m U V uIn vIn) s U' V' uIn w w [] base e₀ k' X' := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X len St
      have : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      have hv : vIn = uOut := St.path
      subst hv
      exact ⟨rfl,U,V,vIn,k,X,St⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · have hv : vIn = uOut := St.path
        subst hv
        exact ⟨rfl,U,V,vIn,k,X,St⟩
      have lenRest : rest.length ≤ n := by simpa using len
      simp only [sweep]
      split_ifs with hf
      · have val := (T.sweepState_afterJ_value m s U V uIn uOut vIn f rest base e₀ k X St hf).1
        have St' := T.sweepState_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨v,rest'⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
        exact ⟨val.trans v,rest'⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := St.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepState m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X := St.mono T (Nat.le_succ k)
          have yoNew := sweepName_not_mem m base k St.fresh 0
          have val := (T.sweepState_beforeJ_value m s U V uIn uOut f.hostOut [] f base e₀ k X St₁ hf' yoNew).1
          have St₂ := T.sweepState_beforeJ_next m s U V uIn uOut f.hostOut [] f base e₀ k X St₁ hf' yoNew
          obtain ⟨v,rest'⟩ := ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂
          exact ⟨val.trans v,rest'⟩
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          have val₁ := (T.sweepState_pass_value m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates).1
          have St₁ := T.sweepState_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have yoNew := T.sweepState_pass_yoNew m s U V uIn uOut vIn f rest base e₀ k X St
          rw [p0] at yoNew
          have val₂ := (T.sweepState_beforeJ_value _ s U V uIn f.hostIn vIn _ _ base e₀ k _ St₁ hf' yoNew).1
          have St₂ := T.sweepState_beforeJ_next _ s U V uIn f.hostIn vIn _ _ base e₀ k _ St₁ hf' yoNew
          obtain ⟨v,rest'⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          exact ⟨val₁.trans (val₂.trans v),rest'⟩

end ReplayTable

end SymPlGH.Record.Direct
