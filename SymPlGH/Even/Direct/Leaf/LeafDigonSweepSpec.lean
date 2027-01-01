module

public import SymPlGH.Even.Direct.Leaf.LeafDigonSweep

/-!
# The sweep of a black leaf petal whose hub has degree two keeps the value

See Lemmas 14.9 and 14.11. From a state of the sweep of the digon, the sweep
(`sweepT`) keeps the value and ends in a state of the sweep with an empty interval, whose endpoints are those computed
by
`sweepEndT` (`sweepT_spec`). The endpoint of the hub has received a graft exactly when a leaf of the interval has the
shore of the hub, and the endpoint of the leaf exactly when a leaf has the other shore (`sweepEndT_othersU`,
`sweepEndT_othersV`); passing a leaf over the rest of the interval keeps the shores of the leaves
(`shiftPath_map_shore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Moving a host path keeps the shores of its leaves. -/
theorem shiftPath_map_shore (h : ℕ) : ∀ (fs : List FringeLeaf) (a : ℕ),
    (shiftPath a h fs).map FringeLeaf.shore = fs.map FringeLeaf.shore
  | [], _ => rfl
  | [_], _ => rfl
  | f :: g :: rest, a => by
      rw [show shiftPath a h (f :: g :: rest) = { f with hostIn := a } :: shiftPath g.hostIn h (g :: rest) from rfl,
        List.map_cons,shiftPath_map_shore h (g :: rest) g.hostIn]
      rfl

/-- Renaming the old ribbons of the leaves and moving the path keeps the shores of the leaves. -/
theorem shiftRename_map_shore (σ : ℕ → ℕ) (a h : ℕ) (fs : List FringeLeaf) :
    (shiftPath a h (fs.map (renameLeaf σ))).map FringeLeaf.shore = fs.map FringeLeaf.shore := by
  rw [shiftPath_map_shore,List.map_map]
  rfl

/-- A shifted renamed path has a leaf on a shore exactly when the original path does. -/
theorem mem_shiftRename_shore (σ : ℕ → ℕ) (a h : ℕ) (fs : List FringeLeaf) (t : Bool) :
    (∃ g ∈ shiftPath a h (fs.map (renameLeaf σ)), g.shore = t) ↔ ∃ g ∈ fs, g.shore = t := by
  have e := shiftRename_map_shore σ a h fs
  constructor
  · rintro ⟨g,hg,rfl⟩
    have : g.shore ∈ fs.map FringeLeaf.shore := e ▸ List.mem_map_of_mem hg
    obtain ⟨g₀,hg₀,e₀⟩ := List.mem_map.mp this
    exact ⟨g₀,hg₀,e₀⟩
  · rintro ⟨g,hg,rfl⟩
    have : g.shore ∈ (shiftPath a h (fs.map (renameLeaf σ))).map FringeLeaf.shore := e.symm ▸ List.mem_map_of_mem hg
    obtain ⟨g₀,hg₀,e₀⟩ := List.mem_map.mp this
    exact ⟨g₀,hg₀,e₀⟩

namespace ReplayTable

/-- **The legs grafted at the hub** (Lemma 14.9): the other legs of the endpoint of the hub after the sweep are new legs
followed by its other legs before it, with new legs exactly when a leaf of the interval has the shore of the hub. -/
theorem sweepEndT_othersU (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : GraftSide) (uOut vIn : ℕ),
    fs.length ≤ n → ∃ l, (sweepEndT s base n k fs U V uOut vIn).1.others = l ++ U.others ∧
      (l = [] ↔ ∀ f ∈ fs, f.shore ≠ s)
  | 0, _, fs, U, V, _, _, len => ⟨[],rfl,by simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp len)]⟩
  | _ + 1, _, [], U, V, _, _, _ => ⟨[],rfl,by simp⟩
  | n + 1, k, f :: rest, U, V, uOut, vIn, len => by
      have lr : rest.length ≤ n := by simpa using len
      simp only [sweepEndT]
      split_ifs with hf
      · obtain ⟨l,hl,-⟩ := sweepEndT_othersU s base n (k+1) rest
          { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others } V f.hostOut vIn lr
        refine ⟨l ++ [sweepName base k 1],by rw [hl]; simp,?_⟩
        constructor
        · intro h; simp at h
        · intro h; exact absurd hf (h f List.mem_cons_self)
      · obtain ⟨l,hl,hiff⟩ := sweepEndT_othersU s base n (k+2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
          { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uOut
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn
          (by rw [shiftPath_length,List.length_map]; exact lr)
        refine ⟨l,hl,?_⟩
        rw [hiff]
        have e := mem_shiftRename_shore (sweepPassName base k rest) f.hostIn f.hostOut rest s
        constructor
        · intro h g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact hf
          · intro hs; exact h _ ((e.mpr ⟨g,hg,hs⟩).choose_spec.1) (e.mpr ⟨g,hg,hs⟩).choose_spec.2
        · intro h g hg hs
          obtain ⟨g₀,hg₀,e₀⟩ := e.mp ⟨g,hg,hs⟩
          exact h g₀ (List.mem_cons_of_mem _ hg₀) e₀

/-- **The legs grafted at the leaf** (Lemma 14.9): the other legs of the endpoint of the leaf after the sweep are its
other legs before it followed by new legs, with new legs exactly when a leaf of the interval has the other shore. -/
theorem sweepEndT_othersV (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : GraftSide) (uOut vIn : ℕ),
    fs.length ≤ n → ∃ l, (sweepEndT s base n k fs U V uOut vIn).2.1.others = V.others ++ l ∧
      (l = [] ↔ ∀ f ∈ fs, f.shore = s)
  | 0, _, fs, U, V, _, _, len => ⟨[],by simp [sweepEndT],by simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp len)]⟩
  | _ + 1, _, [], U, V, _, _, _ => ⟨[],by simp [sweepEndT],by simp⟩
  | n + 1, k, f :: rest, U, V, uOut, vIn, len => by
      have lr : rest.length ≤ n := by simpa using len
      simp only [sweepEndT]
      split_ifs with hf
      · obtain ⟨l,hl,hiff⟩ := sweepEndT_othersV s base n (k+1) rest
          { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others } V f.hostOut vIn lr
        refine ⟨l,hl,?_⟩
        rw [hiff]
        constructor
        · intro h g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact hf
          · exact h g hg
        · intro h g hg; exact h g (List.mem_cons_of_mem _ hg)
      · obtain ⟨l,hl,-⟩ := sweepEndT_othersV s base n (k+2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
          { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uOut
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn
          (by rw [shiftPath_length,List.length_map]; exact lr)
        refine ⟨sweepName base (k+1) 1 :: l,by rw [hl]; simp,?_⟩
        constructor
        · intro h; simp at h
        · intro h; exact absurd (h f List.mem_cons_self) hf

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The sweep of a black leaf petal whose hub has degree two keeps the value** (Lemma 14.9): from
a state of the sweep,
the sweep of the interval keeps the value and ends in a state of the sweep with an empty interval, whose endpoints are
those of `sweepEndT`. -/
theorem sweepT_spec (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepStateT m s U V uIn uOut vIn fs base e₀ k X →
      macroDenote T.alphabet m = macroDenote T.alphabet (T.sweepT s base e₀ n k fs m U V uIn vIn) ∧
      ∃ X' : List MacroVertex, T.SweepStateT (T.sweepT s base e₀ n k fs m U V uIn vIn) s
        (sweepEndT s base n k fs U V uOut vIn).1 (sweepEndT s base n k fs U V uOut vIn).2.1 uIn
        (sweepEndT s base n k fs U V uOut vIn).2.2 (sweepEndT s base n k fs U V uOut vIn).2.2 [] base e₀
        (k + 2 * n) X' := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X len St
      have : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      have hv : vIn = uOut := St.core.path
      subst hv
      exact ⟨rfl,X,St.mono T (by omega)⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · have hv : vIn = uOut := St.core.path
        subst hv
        exact ⟨rfl,X,St.mono T (by omega)⟩
      have lenRest : rest.length ≤ n := by simpa using len
      simp only [sweepT,sweepEndT]
      split_ifs with hf
      · have val := (T.sweepStateT_after_value m s U V uIn uOut vIn f rest base e₀ k X St hf).1
        have St' := T.sweepStateT_after_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨v,X',rest'⟩ := ih (k+1) rest _ (graftNextAfter U base k) V uIn f.hostOut vIn _ lenRest St'
        exact ⟨val.trans v,X',rest'.mono T (by omega)⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := St.core.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepStateT m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X :=
            St.mono T (Nat.le_succ k)
          have val := (T.sweepStateT_graft_value m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf').1
          have St₂ := T.sweepStateT_graft_next m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          obtain ⟨v,X',rest'⟩ := ih (k+2) [] _ U (graftNext V base (k+1)) uIn uOut f.hostIn _ (Nat.zero_le _) St₂
          exact ⟨val.trans v,X',rest'.mono T (by omega)⟩
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          obtain ⟨val₁,St₁⟩ := T.sweepStateT_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have hfp : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).shore =
              !s := hf'
          have val₂ := (T.sweepStateT_graft_value _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hfp).1
          have St₂ := T.sweepStateT_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hfp
          obtain ⟨v,X',rest'⟩ := ih (k+2) _ _ U (graftNext V base (k+1)) uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          have uOutEq : f.hostIn = uOut := St.core.path.1
          subst uOutEq
          exact ⟨val₁.trans (val₂.trans v),X',rest'.mono T (by omega)⟩

end ReplayTable

end SymPlGH.Record.Direct
