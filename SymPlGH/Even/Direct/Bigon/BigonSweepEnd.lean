module

public import SymPlGH.Even.Direct.Bigon.BigonSweepSpec

/-!
# The endpoints at the end of the sweep

See Lemma 14.9. The sweep changes only the wires of the strips of the two endpoints
and the host ribbon between them; `sweepEnd` computes them by the recursion of the sweep, and the sweep ends in the
state of the sweep with an empty interval on these data (`sweep_end`), the fresh names below the step `k + 2n`; the
other nodes are carried along, renamed as `sweepTrack` computes.

* `sweepEnd`, `sweepTrack`, `ReplayTable.sweep_end`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The two endpoints and the host ribbon between them at the end of the sweep, by the recursion of the sweep. -/
def sweepEnd (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → SlideSide → ℕ → ℕ →
    SlideSide × SlideSide × ℕ
  | 0, _, _, U, V, _, vIn => (U,V,vIn)
  | _ + 1, _, [], U, V, _, vIn => (U,V,vIn)
  | n + 1, k, f :: rest, U, V, uOut, vIn =>
    if f.shore = s then sweepEnd s base n (k+1) rest { U with y₁ := sweepName base k 0 } V f.hostOut vIn
    else sweepEnd s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
      U { V with y₂ := sweepName base (k+1) 0 } uOut
      (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn

/-- A node of the other nodes of a state of the sweep at the end of the sweep: a slide at `U` renames the predecessor
of the bare corner of `U`, through the swap of its fresh name with the host ribbon read by that corner; a slide at `V`
renames the successor of the bare corner of `V`, through the swap of its fresh name with the host ribbon written by that
corner. -/
def sweepTrack (s : Bool) (base : ℕ) : ℕ → ℕ → List FringeLeaf → SlideSide → SlideSide → MacroVertex → MacroVertex
  | 0, _, _, _, _, v => v
  | _ + 1, _, [], _, _, v => v
  | n + 1, k, f :: rest, U, V, v =>
    if f.shore = s then
      sweepTrack s base n (k+1) rest { U with y₁ := sweepName base k 0 } V
        (renameNode (Equiv.swap (sweepName base k 1) U.bin) v)
    else sweepTrack s base n (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
      U { V with y₂ := sweepName base (k+1) 0 } (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout) v)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The end of the sweep** (Lemma 14.9): the sweep of the interval of a state ends in the state of the sweep with an
empty interval on the endpoints computed by `sweepEnd`, its fresh names below the step `k + 2n`. -/
theorem sweep_end (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X →
      ∃ X' : List MacroVertex, T.SweepState (T.sweep s base e₀ n k fs m U V uIn vIn) s
        (sweepEnd s base n k fs U V uOut vIn).1 (sweepEnd s base n k fs U V uOut vIn).2.1 uIn
        (sweepEnd s base n k fs U V uOut vIn).2.2 (sweepEnd s base n k fs U V uOut vIn).2.2 [] base e₀ (k + 2 * n) X' ∧
        ∀ v ∈ X, sweepTrack s base n k fs U V v ∈ X' := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X len St
      have : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      have hv : vIn = uOut := St.path
      subst hv
      exact ⟨X,St.mono T (by omega),fun v hv => hv⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · have hv : vIn = uOut := St.path
        subst hv
        exact ⟨X,St.mono T (by omega),fun v hv => hv⟩
      have lenRest : rest.length ≤ n := by simpa using len
      simp only [sweep,sweepEnd,sweepTrack]
      split_ifs with hf
      · have St' := T.sweepState_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨X',St'',tr⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
        exact ⟨X',St''.mono T (by omega),fun v hv => tr _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem hv)))⟩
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
          have St₂ := T.sweepState_beforeJ_next m s U V uIn uOut f.hostOut [] f base e₀ k X St₁ hf'
            (sweepName_not_mem m base k St.fresh 0)
          obtain ⟨X',St'',tr⟩ := ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂
          exact ⟨X',St''.mono T (by omega),fun v hv => tr _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map_of_mem hv)))⟩
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          have hu : f.hostIn = uOut := St.path.1
          have St₁ := T.sweepState_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have yoNew := T.sweepState_pass_yoNew m s U V uIn uOut vIn f rest base e₀ k X St
          rw [p0] at yoNew
          have St₂ := T.sweepState_beforeJ_next _ s U V uIn f.hostIn vIn _ _ base e₀ k _ St₁ hf' yoNew
          obtain ⟨X',St'',tr⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          rw [← hu]
          exact ⟨X',St''.mono T (by omega),fun v hv => tr _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map_of_mem (List.mem_append_left _ hv))))⟩

end ReplayTable

end SymPlGH.Record.Direct
