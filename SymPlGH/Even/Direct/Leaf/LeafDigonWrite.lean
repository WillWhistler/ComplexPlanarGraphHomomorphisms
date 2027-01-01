module

public import SymPlGH.Even.Direct.Leaf.LeafDigonPrepare
public import SymPlGH.Even.Direct.Leaf.LeafDigonCloseCases
public import SymPlGH.Even.Direct.Leaf.LeafDigonTyped

/-!
# The writer of a black leaf petal whose hub has degree two

See Lemmas 14.9 and 14.11. When the hub of a black leaf petal has degree two, the
leaf and the hub form a digon. Its writer (`tag2WriteDigon`) prepares both endpoints as endpoints of degree two
(`tag2PrepareT`), sweeps the interval (`sweepT`: a leaf of the shore of the hub is grafted onto the COPY node of the hub
just after the corner of the face there, a leaf of the other shore passes the rest of the interval and is grafted onto
the COPY node of the leaf just before the corner of the face there), and closes the digon by the endpoints that
received grafts (`closeDigon`). When both endpoints receive grafts it is `tag2WriteT` (`tag2WriteDigon_of_grafts`).
The value is kept up to `q` to the power `tag2DigonExp`: `-1` when both shores occur among the leaves of the interval,
`0` when one does, `1` when the interval is empty (`tag2WriteDigon_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The exponent of `q` in the factor of the digon: `-1` when both shores occur among the leaves of the interval, `0`
when one does, `1` when the interval is empty. -/
def tag2DigonExp (M : LiveMap) (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (d b : ℕ) : ℤ :=
  if (∃ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)) ∧
      (∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) then -1
  else if tag1Interval M hostIn fringe d b = [] then 1 else 0

/-- **The exponent of the closing read off the interval** (Lemma 14.9): from endpoints without grafts, the endpoints
after the sweep received grafts exactly as the shores of the leaves of the interval say. -/
theorem digonClosingExp_sweepEndT (s : Bool) (base k : ℕ) (fs : List FringeLeaf) (U V : GraftSide) (uOut vIn : ℕ)
    (hU : U.others = []) (hV : V.others = []) :
    digonClosingExp (sweepEndT s base fs.length k fs U V uOut vIn).1
        (sweepEndT s base fs.length k fs U V uOut vIn).2.1 =
      if (∃ f ∈ fs, f.shore = s) ∧ (∃ f ∈ fs, f.shore ≠ s) then -1 else if fs = [] then 1 else 0 := by
  obtain ⟨l,hl,hl'⟩ := ReplayTable.sweepEndT_othersU s base fs.length k fs U V uOut vIn le_rfl
  obtain ⟨l',hv,hv'⟩ := ReplayTable.sweepEndT_othersV s base fs.length k fs U V uOut vIn le_rfl
  rw [hU,List.append_nil] at hl
  rw [hV,List.nil_append] at hv
  unfold digonClosingExp
  rw [hl,hv]
  by_cases a : ∃ f ∈ fs, f.shore = s <;> by_cases c : ∃ f ∈ fs, f.shore ≠ s
  · have h1 : l ≠ [] := fun h => by obtain ⟨f,hf,e⟩ := a; exact hl'.mp h f hf e
    have h2 : l' ≠ [] := fun h => by obtain ⟨f,hf,e⟩ := c; exact e (hv'.mp h f hf)
    rw [ite_eq_right h1,ite_eq_right h2,ite_eq_left ⟨a,c⟩]
  · have h1 : l ≠ [] := fun h => by obtain ⟨f,hf,e⟩ := a; exact hl'.mp h f hf e
    have h2 : l' = [] := hv'.mpr fun f hf => Classical.byContradiction fun e => c ⟨f,hf,e⟩
    have hfs : fs ≠ [] := by obtain ⟨f,hf,-⟩ := a; exact List.ne_nil_of_mem hf
    rw [ite_eq_right h1,ite_eq_left h2,ite_eq_right (fun h => c h.2),ite_eq_right hfs]
  · have h1 : l = [] := hl'.mpr fun f hf e => a ⟨f,hf,e⟩
    have h2 : l' ≠ [] := fun h => by obtain ⟨f,hf,e⟩ := c; exact e (hv'.mp h f hf)
    have hfs : fs ≠ [] := by obtain ⟨f,hf,-⟩ := c; exact List.ne_nil_of_mem hf
    rw [ite_eq_left h1,ite_eq_right h2,ite_eq_right (fun h => a h.1),ite_eq_right hfs]
  · have h1 : l = [] := hl'.mpr fun f hf e => a ⟨f,hf,e⟩
    have h2 : l' = [] := hv'.mpr fun f hf => Classical.byContradiction fun e => c ⟨f,hf,e⟩
    have hfs : fs = [] := List.eq_nil_iff_forall_not_mem.mpr fun f hf => by
      by_cases e : f.shore = s
      · exact a ⟨f,hf,e⟩
      · exact c ⟨f,hf,e⟩
    rw [ite_eq_left h1,ite_eq_left h2,ite_eq_right (fun h => a h.1),ite_eq_left hfs]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The writer of the black leaf petal whose hub has degree two** (tag 2, Lemmas 14.9 and 14.11): the preparation and
the sweep of `tag2WriteT`, then `closeDigon` by the endpoints that received grafts. -/
def tag2WriteDigon (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : Macro :=
  let e := M.face d
  let se := M.shore e
  let e₀ := m.1.length
  let U := leafSide (root e) (stem e) b 4
  let V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
  let fs := tag1Interval M hostIn fringe d b
  let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
  let n := fs.length
  let E := sweepEndT se b n 8 fs U V (hostName (M.name e)) vIn
  T.closeDigon (T.sweepT se b e₀ n 8 fs (T.tag2PrepareT M hostIn root stem fringe d b m) U V (hostIn e) vIn) se E.1
    E.2.1 (hostIn e) E.2.2 b (8 + 2 * n) e₀

/-- **The writer of the black leaf petal whose hub has degree two** (tag 2, Lemmas 14.9 and 14.11): on a written state
at a black leaf petal whose hub has degree two, with a base above every name of the drawing, the written drawing has
the value of the state up to `q` to the power `tag2DigonExp`, is well formed, and every typing of the route with
physical labels of list `1` is kept. -/
theorem tag2WriteDigon_value (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = (T.q : K) ^ tag2DigonExp M hostIn fringe d b *
        macroDenote T.alphabet (T.tag2WriteDigon M hostIn root stem fringe d b m) ∧
      (T.tag2WriteDigon M hostIn root stem fringe d b m).WellFormed ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m (T.tag2WriteDigon M hostIn root stem fringe d b m) := by
  obtain ⟨v₁,⟨X,St⟩,t₁⟩ := T.digonPrepare_state M m hostIn legs physical old root stem fringe W d bl rr b hb mates
  set fs := tag1Interval M hostIn fringe d b with hfs
  set U := leafSide (root (M.face d)) (stem (M.face d)) b 4 with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    with hV
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  obtain ⟨v₂,X',St'⟩ := T.sweepT_spec (M.shore (M.face d)) b m.1.length mates fs.length 8 fs _ U V (hostIn (M.face d))
    (hostName (M.name (M.face d))) vIn X le_rfl St
  have t₂ := fun (R : RouteTyping) (P : T.PhysicalOne R) => T.sweepT_typed R P (M.shore (M.face d)) b m.1.length
    mates fs.length 8 fs _ U V (hostIn (M.face d)) (hostName (M.name (M.face d))) vIn X le_rfl St
  obtain ⟨v₃,wf₃,t₃⟩ := T.closeDigon_value _ (M.shore (M.face d)) _ _ (hostIn (M.face d)) _ b m.1.length
    (8 + 2 * fs.length) X' St' mates T.q_nonzero
  have ex : digonClosingExp (sweepEndT (M.shore (M.face d)) b fs.length 8 fs U V (hostName (M.name (M.face d))) vIn).1
      (sweepEndT (M.shore (M.face d)) b fs.length 8 fs U V (hostName (M.name (M.face d))) vIn).2.1 =
      tag2DigonExp M hostIn fringe d b := by
    rw [digonClosingExp_sweepEndT (M.shore (M.face d)) b 8 fs U V _ vIn rfl rfl]; rfl
  exact ⟨v₁.trans (v₂.trans (v₃.trans (by rw [ex]; rfl))),wf₃,
    fun R P => (t₁ R P).trans T ((t₂ R P).trans T (t₃ R P))⟩

end ReplayTable

end SymPlGH.Record.Direct
