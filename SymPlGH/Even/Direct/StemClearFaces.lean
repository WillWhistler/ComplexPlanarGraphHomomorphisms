module

public import SymPlGH.Even.Direct.StemClearWritten

@[expose] public section

attribute [local simp] Function.swap

/-!
# The faces after the clearing of the stem of a black dart through its COPY node

Lemmas 14.7 and 14.23 and Theorem 14.10 (the moved chain visits the other legs in cyclic
order). The moved chain of a clearing runs around the vertex against the rotation: the strip on a dart `k` reads the
wire written by the strip on the next dart `rot (rot k)` (`clearLinks_adj`), or the bundle `B` of the cleared stem
when `rot (rot k)` is the cleared dart (`clearLinks_head`). So every wire of the chain lies on the white face between
two consecutive darts: the face before the dart whose strip writes it. The face assignment after the step puts `B` on
the face before the cleared dart and every other wire on the face before the dart that writes it (`clearedFace`). For
any clearing at a vertex, read in the rotation from the dart after the cleared one, the moved strip of every dart then
has its outer ribbon on the face after the dart and its inner ribbon on the face before it, and the outgoing wire lies
on the face after the cleared dart (`chainFaces`, which needs only the rotation at the vertex and the names); on a
written drawing the two junctions of the bundle keep the faces of the two sides of the cleared stem
(`clearRoot_faces`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- Looking up a different key skips the head. -/
theorem lookup_skip {β : Type} (x k : ℕ) (v : β) (L : List (ℕ × β)) (h : x ≠ k) :
    ((k, v) :: L).lookup x = L.lookup x := by
  simp [List.lookup, beq_false_of_ne h]

/-- The first components of the clearing links are the first components of the chain. -/
theorem clearLinks_fst : ∀ (y : ℕ) (us : List (ℕ × ℕ × ℕ)), (clearLinks y us).map Prod.fst = us.map (·.1)
  | _, [] => rfl
  | y, (o, f, w) :: us => by simp [clearLinks, clearLinks_fst w us]

/-- The strip of the first old leg of a clearing chain reads the incoming wire. -/
theorem clearLinks_head (y : ℕ) (u : ℕ × ℕ × ℕ) (us : List (ℕ × ℕ × ℕ)) :
    (clearLinks y (u :: us)).lookup u.1 = some (y, u.2.2, u.1, false) := by
  obtain ⟨o, f, w⟩ := u
  simp [clearLinks, List.lookup]

/-- **Consecutive strips of a clearing chain share a wire**: the strip on the next old leg reads the wire written by the
strip on the previous one. -/
theorem clearLinks_adj : ∀ (y : ℕ) (us : List (ℕ × ℕ × ℕ)) (P : List ℕ) (x x' : ℕ) (Q : List ℕ),
    (us.map (·.1)).Nodup → us.map (·.1) = P ++ x :: x' :: Q →
    ∃ l l', (clearLinks y us).lookup x = some l ∧ (clearLinks y us).lookup x' = some l' ∧ l'.1 = l.2.1
  | _, [], P, _, _, _, _, h => by cases P <;> simp at h
  | y, (o, f, w) :: us, P, x, x', Q, nd, h => by
      have nd' := List.nodup_cons.mp nd
      cases P with
      | nil =>
          simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, h₂⟩ := h
          obtain ⟨u, us', rfl, hu, -⟩ := List.map_eq_cons_iff.mp h₂
          have ne' : x' ≠ o := fun e => nd'.1 (by rw [← e, ← hu]; exact List.mem_cons_self)
          refine ⟨(y, w, o, false), (w, u.2.2, u.1, false), by simp [clearLinks, List.lookup], ?_, rfl⟩
          simp only [clearLinks]
          rw [lookup_skip _ _ _ _ ne', ← hu]
          exact clearLinks_head w u us'
      | cons p P' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
          obtain ⟨hop, h₂⟩ := h
          have hx : x ∈ us.map (·.1) := by rw [h₂]; simp
          have hx' : x' ∈ us.map (·.1) := by rw [h₂]; simp
          have ne₁ : x ≠ o := fun e => nd'.1 (e ▸ hx)
          have ne₂ : x' ≠ o := fun e => nd'.1 (e ▸ hx')
          obtain ⟨l, l', h₁, h₂', e⟩ := clearLinks_adj w us P' x x' Q nd'.2 h₂
          refine ⟨l, l', ?_, ?_, e⟩
          · simp only [clearLinks]; rw [lookup_skip _ _ _ _ ne₁]; exact h₁
          · simp only [clearLinks]; rw [lookup_skip _ _ _ _ ne₂]; exact h₂'

/-- The strip of a clearing chain at an old leg writes the wire of its entry. -/
theorem clearLinks_entry : ∀ (y : ℕ) (us : List (ℕ × ℕ × ℕ)), (us.map (·.1)).Nodup → ∀ u ∈ us,
    ∃ a, (clearLinks y us).lookup u.1 = some (a, u.2.2, u.1, false)
  | _, [], _, _, h => absurd h List.not_mem_nil
  | y, (o, f, w) :: us, nd, u, hu => by
      have nd' := List.nodup_cons.mp nd
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨y, by simp [clearLinks, List.lookup]⟩
      · have ne : u.1 ≠ o := fun e => nd'.1 (List.mem_map.mpr ⟨u, hu, e⟩)
        obtain ⟨a, ha⟩ := clearLinks_entry w us nd'.2 u hu
        exact ⟨a, by simp only [clearLinks]; rw [lookup_skip _ _ _ _ ne]; exact ha⟩

/-- The strip on the last old leg of a clearing chain writes the outgoing wire of the chain. -/
theorem clearLinks_last : ∀ (y : ℕ) (us pre : List (ℕ × ℕ × ℕ)) (u : ℕ × ℕ × ℕ), us = pre ++ [u] →
    (us.map (·.1)).Nodup → ∃ a, (clearLinks y us).lookup u.1 = some (a, chainOut y us, u.1, false)
  | _, [], pre, u, h, _ => by cases pre <;> simp at h
  | y, [v], pre, u, h, _ => by
      have : v = u := by
        cases pre with
        | nil => simpa using h
        | cons p pre' => cases pre' <;> simp at h
      subst this
      exact ⟨y, by obtain ⟨o, f, w⟩ := v; simp [clearLinks, List.lookup, chainOut]⟩
  | y, v :: v' :: rest, pre, u, h, nd => by
      have nd' := List.nodup_cons.mp nd
      cases pre with
      | nil => simp at h
      | cons p pre' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h₂⟩ := h
          have hu : u ∈ v' :: rest := by rw [h₂]; simp
          have ne : u.1 ≠ v.1 := fun e => nd'.1 (List.mem_map.mpr ⟨u, hu, e⟩)
          obtain ⟨a, ha⟩ := clearLinks_last v.2.2 (v' :: rest) pre' u h₂ nd'.2
          refine ⟨a, ?_⟩
          obtain ⟨o, f, w⟩ := v
          simp only [clearLinks, chainOut] at ha ⊢
          rw [lookup_skip _ _ _ _ ne]
          exact ha

/-- A lookup in a list keyed injectively. -/
theorem lookup_map_inj {β : Type} (f : ℕ → ℕ) (g : ℕ → β) : ∀ (ds : List ℕ), (∀ a ∈ ds, ∀ b ∈ ds, f a = f b → a = b) →
    ∀ k ∈ ds, (ds.map fun k => (f k, g k)).lookup (f k) = some (g k)
  | [], _, _, h => absurd h List.not_mem_nil
  | d :: ds, inj, k, hk => by
      rcases List.mem_cons.mp hk with rfl | hk
      · simp [List.lookup]
      · by_cases e : f k = f d
        · obtain rfl := inj k (List.mem_cons_of_mem _ hk) d List.mem_cons_self e
          simp [List.lookup]
        · simp only [List.map_cons]
          rw [lookup_skip _ _ _ _ e]
          exact lookup_map_inj f g ds (fun a ha b hb => inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
            k hk

/-- Looking up a key that is no image gives nothing. -/
theorem lookup_map_none {β : Type} (f : ℕ → ℕ) (g : ℕ → β) (ds : List ℕ) (x : ℕ) (h : ∀ k ∈ ds, f k ≠ x) :
    (ds.map fun k => (f k, g k)).lookup x = none := by
  refine lookup_none_of_not_mem' _ x ?_
  simp only [List.map_map, Function.comp_def, List.mem_map, not_exists, not_and]
  exact fun k hk e => h k hk e

/-- The wire written by the strip of the moved chain on the dart `k`. -/
def clearedOut (root : ℕ → ℕ) (B : ℕ) (ts : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ :=
  ((((clearLinks B (revChain ts)).lookup (root k)).map (·.2.1))).getD 0

/-- **The face assignment after a clearing**: the bundle `B` on the face before the cleared dart `i`, the wire written
by the moved strip on a dart `k` of `ds` on the face before `k`, every other ribbon on its face before the step. -/
def clearedFace (M : LiveMap) (rf root : ℕ → ℕ) (i B : ℕ) (ts : List (ℕ × ℕ × ℕ)) (ds : List ℕ) (e : ℕ) : ℕ :=
  if e = B then M.rotBefore i else ((ds.map fun k => (clearedOut root B ts k, M.rotBefore k)).lookup e).getD (rf e)

/-- **The faces of the wires of a clearing chain at a vertex** (Section 14). -/
theorem chainFaces (M : LiveMap) (col : M.Coloured) (rf root : ℕ → ℕ) {c : ℕ} (hc : c ∈ M.blackDarts)
    (ds : List ℕ) (dsB : ∀ k ∈ ds, k ∈ M.blackDarts)
    (adj : ∀ (pre : List ℕ) (a b : ℕ) (post : List ℕ), c :: ds = pre ++ a :: b :: post → M.rot (M.rot a) = b)
    (last : ∀ z, ds.getLast? = some z → M.rot (M.rot z) = c)
    (rootInj : ∀ a ∈ ds, ∀ b ∈ ds, root a = root b → a = b) (ndDs : ds.Nodup)
    (ts : List (ℕ × ℕ × ℕ)) (tsOthers : ts.map (·.1) = ds.map root) (B : ℕ)
    (ndOuts : (B :: ts.map (·.2.2)).Nodup) :
    clearedFace M rf root c B ts ds B = M.rotBefore c ∧
    (∀ e, e ∉ B :: ts.map (·.2.2) → clearedFace M rf root c B ts ds e = rf e) ∧
    (∀ k ∈ ds, ∃ a, (clearLinks B (revChain ts)).lookup (root k) = some (a,clearedOut root B ts k,root k,false) ∧
      M.SameFace (M.pair k) (clearedFace M rf root c B ts ds a) ∧
      clearedFace M rf root c B ts ds (clearedOut root B ts k) = M.rotBefore k) ∧
    (∀ x ∈ ts.map (·.2.2), ∃ k ∈ ds, clearedFace M rf root c B ts ds x = M.rotBefore k) ∧
    (ds ≠ [] → M.SameFace (M.pair c) (clearedFace M rf root c B ts ds (chainOut B ts))) := by
  set rf' := clearedFace M rf root c B ts ds with hrf'
  have ndRoots : (ds.map root).Nodup := ndDs.map_on fun a ha b hb e => rootInj a ha b hb e
  have revFst : (revChain ts).map (·.1) = (ds.map root).reverse := by rw [revChain_fst,tsOthers]
  have ndRev : ((revChain ts).map (·.1)).Nodup := by rw [revFst]; exact List.nodup_reverse.mpr ndRoots
  -- the entry of the moved chain at a dart of the vertex
  have entry : ∀ k ∈ ds, ∃ u ∈ revChain ts, u.1 = root k := by
    intro k hk
    have : root k ∈ (revChain ts).map (·.1) := by rw [revFst,List.mem_reverse]; exact List.mem_map_of_mem hk
    obtain ⟨u,hu,e⟩ := List.mem_map.mp this
    exact ⟨u,hu,e⟩
  have outOf : ∀ k ∈ ds, ∃ a, (clearLinks B (revChain ts)).lookup (root k) =
      some (a,clearedOut root B ts k,root k,false) ∧ clearedOut root B ts k ∈ ts.map (·.2.2) := by
    intro k hk
    obtain ⟨u,hu,e⟩ := entry k hk
    obtain ⟨a,ha⟩ := clearLinks_entry B (revChain ts) ndRev u hu
    rw [e] at ha
    have co : clearedOut root B ts k = u.2.2 := by simp [clearedOut,ha]
    refine ⟨a,by rw [ha,co],?_⟩
    rw [co,← revChain_out ts]; exact List.mem_map_of_mem hu
  have outInj : ∀ a ∈ ds, ∀ b ∈ ds, clearedOut root B ts a = clearedOut root B ts b → a = b := by
    intro a ha b hb e
    obtain ⟨u,hu,eu⟩ := entry a ha
    obtain ⟨u',hu',eu'⟩ := entry b hb
    obtain ⟨x,hx⟩ := clearLinks_entry B (revChain ts) ndRev u hu
    obtain ⟨x',hx'⟩ := clearLinks_entry B (revChain ts) ndRev u' hu'
    have ca : clearedOut root B ts a = u.2.2 := by simp [clearedOut,← eu,hx]
    have cb : clearedOut root B ts b = u'.2.2 := by simp [clearedOut,← eu',hx']
    have ndO : ((revChain ts).map (·.2.2)).Nodup := by rw [revChain_out]; exact (List.nodup_cons.mp ndOuts).2
    have uu : u = u' := List.inj_on_of_nodup_map ndO hu hu' (by rw [← ca,← cb,e])
    exact rootInj a ha b hb (by rw [← eu,← eu',uu])
  have rfB : rf' B = M.rotBefore c := by simp [hrf',clearedFace]
  have rfOut : ∀ k ∈ ds, rf' (clearedOut root B ts k) = M.rotBefore k := by
    intro k hk
    have neB : clearedOut root B ts k ≠ B := by
      intro e
      obtain ⟨-,-,hm⟩ := outOf k hk
      rw [e] at hm
      exact (List.nodup_cons.mp ndOuts).1 hm
    simp only [hrf',clearedFace,neB,↓reduceIte]
    rw [lookup_map_inj (clearedOut root B ts) M.rotBefore ds outInj k hk]
    rfl
  have off : ∀ e, e ∉ B :: ts.map (·.2.2) → rf' e = rf e := by
    intro e he
    have neB : e ≠ B := fun h => he (h ▸ List.mem_cons_self)
    simp only [hrf',clearedFace,neB,↓reduceIte]
    rw [lookup_map_none _ _ ds e (fun k hk h => ?_)]
    · rfl
    · obtain ⟨-,-,hm⟩ := outOf k hk
      exact he (List.mem_cons_of_mem _ (h ▸ hm))
  -- the wire read by the moved strip of a dart: written on the next dart, or the bundle
  have readOf : ∀ k ∈ ds, ∀ l, (clearLinks B (revChain ts)).lookup (root k) = some l →
      (l.1 = B ∧ M.rot (M.rot k) = c) ∨ ∃ k' ∈ ds, l.1 = clearedOut root B ts k' ∧ M.rot (M.rot k) = k' := by
    intro k hk l hlk
    obtain ⟨pre,post,hsplit⟩ := List.append_of_mem hk
    cases post with
    | nil =>
        left
        have hrev : (revChain ts).map (·.1) = root k :: (pre.map root).reverse := by
          rw [revFst,hsplit]; simp
        obtain ⟨u,us,hu,-⟩ : ∃ u us, revChain ts = u :: us ∧ u.1 = root k := by
          rcases h : revChain ts with _ | ⟨u,us⟩
          · rw [h] at hrev; simp at hrev
          · rw [h] at hrev; simp only [List.map_cons,List.cons.injEq] at hrev; exact ⟨u,us,rfl,hrev.1⟩
        refine ⟨?_,last k (by rw [hsplit]; simp)⟩
        have hh := clearLinks_head B u us
        have hu1 : u.1 = root k := by
          have := congrArg (fun L => L.head?) hrev
          rw [hu] at this; simpa using this
        rw [← hu,hu1,hlk] at hh
        rw [Option.some.inj hh]
    | cons k' post' =>
        right
        have hk' : k' ∈ ds := by rw [hsplit]; simp
        have hrev : (revChain ts).map (·.1) =
            (post'.map root).reverse ++ root k' :: root k :: (pre.map root).reverse := by
          rw [revFst,hsplit]; simp
        obtain ⟨l₁,l₂,h₁,h₂,e⟩ := clearLinks_adj B (revChain ts) _ (root k') (root k) _ ndRev hrev
        refine ⟨k',hk',?_,adj (c :: pre) k k' post' (by rw [hsplit]; simp)⟩
        rw [hlk] at h₂
        obtain rfl := Option.some.inj h₂
        rw [e]
        obtain ⟨a₁,ha₁,-⟩ := outOf k' hk'
        rw [ha₁] at h₁
        obtain rfl := Option.some.inj h₁
        rfl
  -- geometry of the faces
  have pairRot : ∀ k ∈ M.blackDarts, M.SameFace (M.pair k) (M.rot k) := by
    intro k hk
    obtain ⟨klt,-⟩ := (M.mem_blackDarts k).mp hk
    exact ⟨1,by simp [LiveMap.face,col.pairPair k klt]⟩
  have rbRot : ∀ k ∈ M.blackDarts, ∀ k', M.rot (M.rot k) = k' → M.rotBefore k' = M.rot k := by
    intro k hk k' e
    obtain ⟨klt,-⟩ := (M.mem_blackDarts k).mp hk
    exact col.rotBefore_eq k' (M.rot k) (col.rotLt k klt) e
  -- every wire of the chain is written by the strip of one dart of the vertex
  have outSurj : ∀ x ∈ ts.map (·.2.2), ∃ k ∈ ds, clearedOut root B ts k = x := by
    intro x hx
    rw [← revChain_out ts] at hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have h1 : u.1 ∈ (revChain ts).map (·.1) := List.mem_map_of_mem hu
    rw [revFst,List.mem_reverse] at h1
    obtain ⟨k,hk,ek⟩ := List.mem_map.mp h1
    obtain ⟨a,ha⟩ := clearLinks_entry B (revChain ts) ndRev u hu
    refine ⟨k,hk,?_⟩
    simp [clearedOut,ek,ha]
  refine ⟨rfB,off,fun k hk => ?_,fun x hx => ?_,fun ne => ?_⟩
  · obtain ⟨a,ha,-⟩ := outOf k hk
    refine ⟨a,ha,?_,rfOut k hk⟩
    rcases readOf k hk _ ha with ⟨e,h2⟩ | ⟨k',hk',e,h2⟩
    · simp only at e
      rw [e,rfB,rbRot k (dsB k hk) c h2]; exact pairRot k (dsB k hk)
    · simp only at e
      rw [e,rfOut k' hk',rbRot k (dsB k hk) k' h2]; exact pairRot k (dsB k hk)
  · obtain ⟨k,hk,rfl⟩ := outSurj x hx
    exact ⟨k,hk,rfOut k hk⟩
  · -- the outgoing wire is written on the dart after `c`
    obtain ⟨d₁,ds',hds'⟩ : ∃ d₁ ds', ds = d₁ :: ds' := by
      rcases ds with _ | ⟨d₁,ds'⟩
      · exact absurd rfl ne
      · exact ⟨d₁,ds',rfl⟩
    have d₁ds : d₁ ∈ ds := by rw [hds']; exact List.mem_cons_self
    have outB' : clearedOut root B ts d₁ = chainOut B (revChain ts) := by
      obtain ⟨pre,u,hsplit⟩ : ∃ pre u, revChain ts = pre ++ [u] := by
        rcases List.eq_nil_or_concat (revChain ts) with h | ⟨pre,u,h⟩
        · have := congrArg List.length revFst
          rw [h,hds'] at this; simp at this
        · exact ⟨pre,u,by rw [h,List.concat_eq_append]⟩
      have hu1 : u.1 = root d₁ := by
        have h2 := congrArg List.getLast? revFst
        rw [hsplit,hds'] at h2
        simpa [List.getLast?_reverse] using h2
      obtain ⟨a,ha⟩ := clearLinks_last B (revChain ts) pre u hsplit ndRev
      rw [hu1] at ha
      simp [clearedOut,ha]
    have rot2c : M.rot (M.rot c) = d₁ := adj [] c d₁ ds' (by rw [hds']; rfl)
    rw [← chainOut_of_outs B (revChain ts) ts (revChain_out ts),← outB',rfOut d₁ d₁ds,rbRot c hc d₁ rot2c]
    exact pairRot c hc

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The faces after the clearing of the stem of a black dart** (Section 14): the moved strip on a dart `k`
of the vertex reads, on the face after `k`, the wire written on the next dart `rot (rot k)` (or the bundle `B` before
the cleared dart) and writes its own wire on the face before `k`; the two junctions keep the faces of the two sides of
the cleared stem. -/
theorem clearRoot_faces (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (rf : ℕ → ℕ) (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (F : StemFaces T M m old stem fringe rf) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ds : List ℕ) (hl : legs (M.vertex i) = root i :: ds.map root)
    (hds : (i :: ds).Perm (M.blackDarts.filter fun k => M.vertex k = M.vertex i)) (ne : stem i ≠ [])
    (ts : List (ℕ × ℕ × ℕ)) (tsne : ts ≠ []) (tsOthers : ts.map (·.1) = ds.map root) (B B' e₀ : ℕ)
    (tsOut : chainOut B ts = B') (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (adj : ∀ (pre : List ℕ) (a b : ℕ) (post : List ℕ), i :: ds = pre ++ a :: b :: post → M.rot (M.rot a) = b)
    (last : ∀ z, ds.getLast? = some z → M.rot (M.rot z) = i) :
    StemFaces T M (T.clearOpt m (M.shore i) (root i) (stem i) ts B B' e₀) (old ++ bundleJunctions m (stem i) B B' e₀)
      (clearedStem root stem i B ts) fringe (clearedFace M rf root i B ts ds) := by
  set m' := T.clearOpt m (M.shore i) (root i) (stem i) ts B B' e₀ with hm'
  obtain ⟨-, W', keep, names, words, -, -⟩ := T.clearRoot_written M m hostIn legs physical old root stem fringe W hi ds
    hl hds ne ts tsne tsOthers B B' e₀ tsOut BNew B'New BB' tsFresh ndts empty helen
  have col := W.coloured
  -- the darts of the vertex and the moved chain
  have ndI : (i :: ds).Nodup := hds.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have dsSub : ∀ k ∈ ds, k ∈ M.blackDarts ∧ M.vertex k = M.vertex i := by
    intro k hk
    have := List.mem_filter.mp (hds.subset (List.mem_cons_of_mem _ hk))
    exact ⟨this.1, of_decide_eq_true this.2⟩
  have ndDs : ds.Nodup := (List.nodup_cons.mp ndI).2
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  obtain ⟨ndG, -⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys
    W.ends W.copyLegs W.paths
  have rootsApart : ∀ j ∈ M.blackDarts, ∀ k ∈ M.blackDarts, j ≠ k → root j ≠ root k := by
    intro j hj k hk jk e
    exact slot_apart (shapePiece M root stem fringe) (shapeSlots M) ndG (mem_shapeSlots M 0 j (by omega) hj)
      (mem_shapeSlots M 0 k (by omega) hk) (by simp [jk]) (head_mem_linkLegs _ _) (e ▸ head_mem_linkLegs _ _)
  have revFst : (revChain ts).map (·.1) = (ds.map root).reverse := by rw [revChain_fst, tsOthers]
  have outs : chainMiddles ts ++ [B'] = ts.map (·.2.2) := by rw [← tsOut]; exact chainMiddles_last' ts B tsne
  have ndOuts : (B :: ts.map (·.2.2)).Nodup := by
    rw [← outs]
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_append.mpr ⟨(List.nodup_append.mp ndts).2.1,
      List.nodup_singleton _, fun a ha c hc e => ?_⟩⟩
    · rcases List.mem_append.mp h with h | h
      · exact (tsFresh B (List.mem_append_right _ h)).2.1 rfl
      · exact BB' (List.mem_singleton.mp h)
    · rw [List.mem_singleton.mp hc] at e
      exact (tsFresh a (List.mem_append_right _ ha)).2.2 e
  have wiresNew : ∀ x ∈ B :: ts.map (·.2.2), x ∉ m.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact BNew
    rw [← outs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (tsFresh x (List.mem_append_right _ hx)).1
    · rw [List.mem_singleton.mp hx]; exact B'New
  have dsne : ds ≠ [] := by
    intro h
    rw [h] at tsOthers
    exact tsne (List.map_eq_nil_iff.mp tsOthers)
  obtain ⟨rfB, off', perK, surj, faceB'⟩ := chainFaces M col rf root hi ds (fun k hk => (dsSub k hk).1) adj last
    (fun a ha b hb e => by
      by_contra ab
      exact rootsApart a (dsSub a ha).1 b (dsSub b hb).1 ab e) ndDs ts tsOthers B ndOuts
  set rf' := clearedFace M rf root i B ts ds with hrf'
  have off : ∀ e ∈ m.2.1.map Prod.fst, rf' e = rf e := fun e he => off' e fun h => wiresNew e h he
  have whiteOf : ∀ k ∈ M.blackDarts, M.rotBefore k ∈ M.darts ∧ M.black (M.rotBefore k) = false := fun k hk =>
    ⟨List.mem_range.mpr (col.rotBefore_white hk).1, (col.rotBefore_white hk).2⟩
  have ysOf : ∀ l ∈ stem i, linkOuter l ∈ m.2.1.map Prod.fst ∧ linkInner l ∈ m.2.1.map Prod.fst := by
    intro l hl
    have y₁ : l.1 ∈ chainYs (stem i) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have y₂ : l.2.1 ∈ chainYs (stem i) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    refine ⟨?_,?_⟩ <;> [rcases linkOuter_mem l with e | e; rcases linkInner_mem l with e | e] <;> rw [e] <;>
      [exact stem_in i hi _ (List.mem_append_right _ y₁); exact stem_in i hi _ (List.mem_append_right _ y₂);
       exact stem_in i hi _ (List.mem_append_right _ y₁); exact stem_in i hi _ (List.mem_append_right _ y₂)]
  have ndOut : ((stem i).map linkOuter).Nodup := outer_nodup _ (W.stemYs i hi)
  have pl := (col.pair_white hi).1
  have bl := (col.rotBefore_white hi).1
  refine ⟨fun hc e he hold => ?_, fun v hv p hp p' hp' => ?_, fun k hk f hf => ?_, fun k hk link hl => ?_⟩
  · -- every ribbon of old letters lies on a white face
    rcases words e he with ⟨em, hw⟩ | ⟨-, hB, -⟩ | ⟨-, hL, hw⟩
    · rw [off e em]
      refine F.darts hc e em ?_
      obtain ⟨a, ha, ho⟩ := hold
      exact ⟨a, by rw [← hw]; exact ha, ho⟩
    · rcases hB with rfl | rfl | hmid
      · rw [rfB]; exact whiteOf i hi
      · obtain ⟨k, hk, hv⟩ := surj _ (by rw [← outs]; exact List.mem_append_right _ (List.mem_singleton_self _))
        rw [hv]; exact whiteOf k (dsSub k hk).1
      · obtain ⟨k, hk, hv⟩ := surj e (by rw [← outs]; exact List.mem_append_left _ hmid)
        rw [hv]; exact whiteOf k (dsSub k hk).1
    · exfalso
      obtain ⟨a, ha, ho⟩ := hold
      rw [hw, (W.chains i hi).1 _ (head_mem_linkLegs _ _), List.mem_singleton] at ha
      rw [ha] at ho
      exact T.strand_notOld _ ho
  · -- the ports of an old node lie on one face
    rcases List.mem_append.mp hv with hv | hv
    · have vIn : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv)
      rw [off _ (W.wf.ports v vIn p hp), off _ (W.wf.ports v vIn p' hp')]
      exact F.olds v hv p hp p' hp'
    · simp only [bundleJunctions, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · have face : ∀ q ∈ (bundleNode e₀ (m.crossAt (chainCross (stem i))) B' (chainCross (stem i))).2,
            M.SameFace (M.pair i) (rf' q.1) := by
          intro q hq
          rcases bundleNode_names _ _ _ _ q hq with e | ⟨l, hl, e⟩
          · rw [e, ← tsOut]; exact faceB' dsne
          · rw [e, off _ (ysOf l hl).1]; exact (F.sides col hi hl).1
        exact sameFace_of_anchor col pl (face p hp) (face p' hp')
      · have face : ∀ q ∈ (unbundleNode e₀ (m.crossAt (chainCross (stem i))) B (chainPartner (stem i))
            (chainCross (stem i))).2, M.SameFace (M.rotBefore i) (rf' q.1) := by
          intro q hq
          rcases unbundleNode_names _ _ _ _ ndOut q hq with e | ⟨l, hl, e⟩
          · rw [e, rfB]; exact M.sameFace_refl _
          · rw [e, off _ (ysOf l hl).2]; exact (F.sides col hi hl).2
        exact sameFace_of_anchor col bl (face p hp) (face p' hp')
  · -- the fringe leaves keep their faces
    obtain ⟨a, b⟩ := F.leaves k hk f hf
    have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    have linkIn : ∀ l ∈ f.links, l.1 ∈ leafRibbons f ∧ l.2.1 ∈ leafRibbons f := by
      intro l hl
      have h₁ : l.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      have h₂ : l.2.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      simp only [leafRibbons, List.mem_cons, List.mem_append]
      exact ⟨Or.inr (Or.inr (Or.inr h₁)), Or.inr (Or.inr (Or.inr h₂))⟩
    refine ⟨by rw [off _ (leafIn k hk f hf _ inputIn)]; exact a, fun l hl => ?_⟩
    rw [off _ (leafIn k hk f hf _ (linkIn l hl).1), off _ (leafIn k hk f hf _ (linkIn l hl).2)]
    exact b l hl
  · -- the strips on the stems
    have viaOld : ∀ l ∈ stem k, ∃ w ∈ M.darts, M.rot w = k ∧
        M.SameFace (M.pair k) (rf' (if l.2.2.2 then l.2.1 else l.1)) ∧
        M.SameFace w (rf' (if l.2.2.2 then l.1 else l.2.1)) := by
      intro l hl'
      have h₁ : l.1 ∈ chainYs (stem k) := List.mem_flatMap.mpr ⟨l, hl', by simp⟩
      have h₂ : l.2.1 ∈ chainYs (stem k) := List.mem_flatMap.mpr ⟨l, hl', by simp⟩
      have o₁ := off _ (stem_in k hk _ (List.mem_append_right _ h₁))
      have o₂ := off _ (stem_in k hk _ (List.mem_append_right _ h₂))
      obtain ⟨w, wD, rw', a, b⟩ := F.stems k hk l hl'
      refine ⟨w, wD, rw', ?_, ?_⟩
      · cases h : l.2.2.2
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at a ⊢; rw [o₁]; exact a
        · simp only [h, ↓reduceIte] at a ⊢; rw [o₂]; exact a
      · cases h : l.2.2.2
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at b ⊢; rw [o₂]; exact b
        · simp only [h, ↓reduceIte] at b ⊢; rw [o₁]; exact b
    by_cases ki : k = i
    · subst ki; simp [clearedStem] at hl
    by_cases kd : k ∈ ds
    · simp only [clearedStem, ki, ↓reduceIte] at hl
      obtain ⟨a, ha, fa, fo⟩ := perK k kd
      rw [ha] at hl
      simp only [Option.toList_some, List.singleton_append, List.mem_cons] at hl
      rcases hl with rfl | hl
      · obtain ⟨klt, -⟩ := (M.mem_blackDarts k).mp hk
        obtain ⟨lt, r⟩ := col.rot_rotBefore k klt
        refine ⟨M.rotBefore k, List.mem_range.mpr lt, r, ?_, ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact fa
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [fo]; exact M.sameFace_refl _
      · exact viaOld link hl
    · have none : (clearLinks B (revChain ts)).lookup (root k) = none := by
        refine lookup_none_of_not_mem' _ _ ?_
        rw [clearLinks_fst, revFst, List.mem_reverse]
        intro h
        obtain ⟨j, hj, e⟩ := List.mem_map.mp h
        exact rootsApart j (dsSub j hj).1 k hk (fun h' => kd (h' ▸ hj)) e
      simp only [clearedStem, ki, ↓reduceIte, none, Option.toList_none, List.nil_append] at hl
      exact viaOld link hl

end ReplayTable

end SymPlGH.Record.Direct
