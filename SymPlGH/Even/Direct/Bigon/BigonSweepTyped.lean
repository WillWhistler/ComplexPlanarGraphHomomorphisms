module

public import SymPlGH.Even.Direct.Bigon.BigonTypedClear
public import SymPlGH.Even.Direct.Bigon.BigonSweepSpec

/-!
# The sweep keeps the route typing

See Section 14. Every step of the sweep of a host interval,
the slide of a leaf of the shore of the first corner, and the pass of a leaf of the other shore over the rest of the
interval followed by its slide before the second corner, each slide with the junction after its visit, is a typed step
from a state of the sweep (`sweepState_afterJ_typed`, `sweepState_pass_typed`, `sweepState_beforeJ_typed`); so is the
whole sweep (`sweep_typed`). No step writes an owner recipe with a coupon, so the one-strand clause of COPY holds with
nothing to check.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The slide of a leaf of the shore of the first corner is a typed step.** -/
theorem sweepState_after_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U V : SlideSide)
    (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) :
    TypedStep T R m (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
      U.bout (sweepName base k 1) (sweepName base k 2) U.others) := by
  have new := sweepName_not_mem m base k St.fresh
  have member := (St.leaves f List.mem_cons_self).1.member
  obtain ⟨hin,-⟩ := St.path
  subst hin
  obtain ⟨nd,oth,sub⟩ := T.sweepState_after_data m s U V uIn vIn f rest base e₀ k X St
  exact T.typedStep_slideAfterPlane R P m St.wf s f _ _ _ _ _ _ _ _ _ _ _ _ _ _ sub rfl rfl nd oth (new 0) (new 1)
    (new 2) member

/-- **The slide of the last leaf before the second corner is a typed step.** -/
theorem sweepState_before_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U V : SlideSide)
    (uIn uOut : ℕ) (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ k X) :
    TypedStep T R m (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn
      V.bin V.bout (sweepName base k 1) (sweepName base k 2) V.others) := by
  have new := sweepName_not_mem m base k St.fresh
  have member := (St.leaves f (List.mem_append_right _ List.mem_cons_self)).1.member
  obtain ⟨nd,oth,sub⟩ := T.sweepState_before_data m s U V uIn uOut fs f base e₀ k X St
  exact T.typedStep_slideBeforePlane R P m St.wf (!s) f _ _ _ _ _ _ _ _ _ _ _ _ _ _ sub rfl rfl nd oth (new 0) (new 1)
    (new 2) member

/-- **The slide of a leaf of the shore of the first corner followed by the junction after its visit is a typed
step.** -/
theorem sweepState_afterJ_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U V : SlideSide)
    (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s) :
    TypedStep T R m (T.slideAfterJ m s f U uIn base k e₀) := by
  have st₀ := T.sweepState_after_typed R P m s U V uIn uOut vIn f rest base e₀ k X St
  have C := (T.sweepState_after_next m s U V uIn uOut vIn f rest base e₀ k X St hf).toCore T
  exact st₀.trans T (C.junction_typed T R P f.shore _ _ _ _ (sweepName base k 3) _
    (slideLeafBefore_perm T f U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 1) U.bin _)
    (T.sweepCore_afterJ_new m s U _ _ _ uIn uOut vIn f rest base e₀ k X (St.toCore T)))

/-- **The slide of the last leaf before the second corner followed by the junction after its visit is a typed
step.** -/
theorem sweepState_beforeJ_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U V : SlideSide)
    (uIn uOut : ℕ) (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ (k+1) X) (hf : f.shore = !s)
    (yoNew : sweepName base k 0 ∉ m.2.1.map Prod.fst) :
    TypedStep T R m (T.slideBeforeJ m s f V uIn f.hostOut base k e₀) := by
  have st₀ := T.sweepState_before_typed R P m s U V uIn uOut fs f base e₀ (k+1) X St
  have C := (T.sweepState_before_next m s U V uIn uOut f.hostOut fs f base e₀ (k+1) X St hf).toCore T
  exact st₀.trans T (C.junction_typed T R P f.shore _ _ _ _ (sweepName base k 0) _
    (slideLeaf_perm T f (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 2) V.bout (sweepName base (k+1) 1) _)
    (T.sweepState_beforeJ_new m s U V uIn uOut f.hostOut fs f base e₀ k X St yoNew))

/-- **The pass of the first leaf over the rest of the interval is a typed step.** -/
theorem sweepState_pass_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U V : SlideSide)
    (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) :
    TypedStep T R m (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) := by
  obtain ⟨hin,path⟩ := St.path
  subst hin
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ := T.sweepState_pass_data m s U V uIn vIn f rest base e₀ k X St hf
  exact T.typedStep_passOpt R P m St.wf (!s) _ rest _ _ _ _ _ _ _ e₀ _ hn path ndOld
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).1.member) ℓOld aOld freshNew ndFresh St.empty.1 St.empty.2

/-- **The sweep of a host interval is a typed step** (Section 14). -/
theorem sweep_typed (R : RouteTyping) (P : T.PhysicalOne R) (s : Bool) (base e₀ : ℕ)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X →
      TypedStep T R m (T.sweep s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _; exact typedStep_refl T R m
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · exact typedStep_refl T R m
      have lenRest : rest.length ≤ n := by simpa using len
      simp only [sweep]
      split_ifs with hf
      · have st₀ := T.sweepState_afterJ_typed R P m s U V uIn uOut vIn f rest base e₀ k X St hf
        have St' := T.sweepState_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        exact st₀.trans T (ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St')
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        have stP := T.sweepState_pass_typed R P m s U V uIn uOut vIn f rest base e₀ k X St hf'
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
          have stB := T.sweepState_beforeJ_typed R P m s U V uIn uOut [] f base e₀ k X St₁ hf' yoNew
          have St₂ := T.sweepState_beforeJ_next m s U V uIn uOut f.hostOut [] f base e₀ k X St₁ hf' yoNew
          exact stB.trans T (ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂)
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          rw [p0] at stP
          simp only [p0]
          have St₁ := T.sweepState_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have yoNew := T.sweepState_pass_yoNew m s U V uIn uOut vIn f rest base e₀ k X St
          rw [p0] at yoNew
          have stB := T.sweepState_beforeJ_typed R P _ s U V uIn f.hostIn
            (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) base e₀ k _ St₁ hf'
            yoNew
          have St₂ := T.sweepState_beforeJ_next _ s U V uIn f.hostIn vIn _ _ base e₀ k _ St₁ hf' yoNew
          exact (stP.trans T stB).trans T (ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂)

end ReplayTable

end SymPlGH.Record.Direct
