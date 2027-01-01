module

public import SymPlGH.Even.Direct.White.WhiteBigonChordWords
public import SymPlGH.Even.Direct.White.WhiteBigonChordRest
public import SymPlGH.Even.Direct.SlideJunction

/-!
# The move on a white bigon read as one chord keeps the route typing

Theorem 14.10 and Lemmas 14.23 and 14.34. The unfolded
segment is written at the listed types: its strips and corners are physical coupons of list `1`, and each grouping
junction is the cup of the word its outer `Y` ribbon carries (`unfoldNodes_typed`). The writer of the chord carries
every node outside the old region, carries the interior (its nodes read `e₁` in place of `u`, with the same word), and
writes the COPY nodes, the surviving corner and the unfolded segment at the listed types
(`ReplayTable.tag3WriteChordSeg_typed`). With the renaming and the appended empty word, the move on a written state is
a typed step (`tag3WriteChord_typed`), so the state after the move is route-typed (`tag3StateChord_routeTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

namespace ReplayTable

/-- **The unfolded segment is written at the listed types** (Theorem 14.10 and Lemmas 14.23 and 14.34): its strips and
corners are
physical coupons of list `1`; each grouping junction bundles the outer `Y` ribbon of its strip into the ribbon it
writes, both carrying the word `W` at the address `aW`. -/
theorem unfoldNodes_typed (R : RouteTyping) (P : T.PhysicalOne R) (d : Macro) (e₀ aW : ℕ)
    (empty : d.1.word e₀ = []) (he₀ : e₀ < d.1.length) (haW : aW < d.1.length) :
    ∀ (h yIn b yOut : ℕ) (ts : List SegTerm), (∀ t ∈ ts, macroWord d t.yo = d.1.word aW) →
      (∀ t ∈ ts.dropLast, macroWord d t.y = d.1.word aW) → macroWord d yOut = d.1.word aW →
      ∀ v ∈ T.unfoldNodes e₀ aW h yIn b yOut ts, NodeTypedIn T R d v
  | _, _, _, _, [], _, _, _, v, hv => absurd hv List.not_mem_nil
  | h, yIn, b, yOut, [t], wyo, _, wOut, v, hv => by
      simp only [unfoldNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact P.strip d _ _ _ _ _
      · refine nodeTypedIn_bundle T R d e₀ aW t.yo [(yOut, false)] empty he₀ haW ?_ ?_
        · rw [crossWord_single, wOut]
        · rw [crossWord_single, wOut, wyo t List.mem_cons_self]
      · exact P.corner d _ _ _ _
  | h, yIn, b, yOut, t :: t' :: ts, wyo, wy, wOut, v, hv => by
      have yt : macroWord d t.y = d.1.word aW := wy t (by simp)
      simp only [unfoldNodes, List.cons_append, List.mem_cons, List.nil_append] at hv
      rcases hv with rfl | rfl | rfl | hv
      · exact P.strip d _ _ _ _ _
      · refine nodeTypedIn_bundle T R d e₀ aW t.yo [(t.y, false)] empty he₀ haW ?_ ?_
        · rw [crossWord_single, yt]
        · rw [crossWord_single, yt, wyo t List.mem_cons_self]
      · exact P.corner d _ _ _ _
      · refine unfoldNodes_typed R P d e₀ aW empty he₀ haW t.x t.y b yOut (t' :: ts)
          (fun t'' h'' => wyo t'' (List.mem_cons_of_mem _ h'')) (fun t'' h'' => wy t'' ?_) wOut v hv
        rw [List.dropLast_cons_cons]
        exact List.mem_cons_of_mem _ h''

/-- **The writer of tag 3 on a white bigon read as one chord is a typed step** (Theorem 14.10 and
Lemmas 14.23 and 14.34): the nodes outside the old region are carried, the interior is carried with
`e₁` read in place of `u` (the
two carry the same word), and the COPY nodes, the surviving corner and the unfolded segment are written at the listed
types; the outer ribbon `e₃` of the deleted `Q` stem carries the word `W` at the address `aW`. -/
theorem tag3WriteChordSeg_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed)
    (legsX legsY IO : List ℕ) (Oold : List MacroVertex) (n : ChordNames) (e₀ aW : ℕ) (empty : m.1.word e₀ = [])
    (he₀ : e₀ < m.1.length) (haW : aW < m.1.length) (t₁ : SegTerm) (rest : List SegTerm) (o₁ : t₁.out = n.d)
    (last : segFinish n.a' (t₁ :: rest) = n.c)
    (sub : (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n).Subperm m.2.2)
    (Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u, n.w])))
    (freshSeg : ∀ t ∈ t₁ :: rest, t.ℓ ∉ m.ribbonNames ∧ t.x ∉ m.ribbonNames ∧ t.yo ∉ m.ribbonNames ∧
      t.y ∉ m.ribbonNames)
    (rxX : n.rx ∈ legsX) (ryY : n.ry ∈ legsY)
    (segNd : (n.c' :: n.e₃ :: n.a :: n.w :: n.a' :: (t₁ :: rest).flatMap SegTerm.names).Nodup)
    (we₃ : macroWord m n.e₃ = m.1.word aW) (we₁ : macroWord m n.e₁ = macroWord m n.u) :
    TypedStep T R m (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m) := by
  obtain ⟨ndI, IBd, -, -, -, newOut, FBd, -, -⟩ :=
    T.tag3WriteChordSeg_names m wf legsX legsY IO Oold n t₁ rest o₁ last sub Oports freshSeg rxX ryY segNd
  obtain ⟨nw, nIO, -, nseg, ndrop⟩ := T.macroWord_tag3WriteChordSeg_new m wf legsX legsY IO Oold n e₀ aW t₁ rest
    o₁ last sub Oports freshSeg rxX ryY segNd
  set m' := T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m with hm'
  set Rg := segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n with hRg
  have prog : m'.1 = m.1 := rfl
  have PO := T.chordSeg_portsOld n legsX legsY IO Oold t₁ rest o₁ last rxX ryY Oports
  have two : ∀ e ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO, (portList Rg).count e = 2 := by
    intro e he
    have c : (portList Rg).count e = (((t₁ :: rest).map SegTerm.out ++ n.oldInner IO) ++
        (((t₁ :: rest).map SegTerm.out ++ n.oldInner IO) ++ chordSegBoundary n legsX legsY rest)).count e :=
      PO.count_eq e
    have h1 := List.count_eq_one_of_mem ndI he
    have h0 := List.count_eq_zero_of_not_mem (IBd e he)
    simp only [List.count_append] at c h1
    omega
  -- a ribbon of the boundary keeps its word
  have keptBd : ∀ e ∈ chordSegBoundary n legsX legsY rest, macroWord m' e = macroWord m e := fun e he =>
    T.macroWord_tag3WriteChordSeg_kept m legsX legsY IO Oold n e₀ aW t₁ rest e (fun hI' => IBd e hI' he)
      (fun hN => FBd e hN he)
  have e₁Bd : n.e₁ ∈ chordSegBoundary n legsX legsY rest := by simp [chordSegBoundary]
  have e₃Bd : n.e₃ ∈ chordSegBoundary n legsX legsY rest := by simp [chordSegBoundary]
  refine ⟨⟨[], by rw [prog, List.append_nil]⟩, fun v' hv' => ?_⟩
  change v' ∈ eraseAll m.2.2 Rg ++
    T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest) at hv'
  rcases List.mem_append.mp hv' with hk | hR
  · -- a node outside the old region is carried
    have hm : v' ∈ m.2.2 := (eraseAll_append_perm m.2.2 Rg sub).subset (List.mem_append_left _ hk)
    refine Or.inl ⟨v', hm, rfl, portWords_congr v' fun p hp => ?_⟩
    have notI : p.1 ∉ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO := fun hI' =>
      eraseAll_away m wf Rg sub p.1 (two p.1 hI') v' hk (List.mem_map_of_mem hp)
    exact T.macroWord_tag3WriteChordSeg_kept m legsX legsY IO Oold n e₀ aW t₁ rest p.1 notI
      fun hN => notI (newOut p.1 hN (wf.ports v' hm p hp))
  · simp only [chordUnfolded, List.cons_append, List.append_assoc, List.mem_cons, List.mem_append,
      List.nil_append] at hR
    rcases hR with rfl | rfl | hO | rfl | hU
    · exact Or.inr (P.copy m' _)
    · exact Or.inr (P.copy m' _)
    · -- the interior, reading `e₁` in place of `u`
      have hO' : v' ∈ Oold.map (renameNode fun e => if e = n.u then n.e₁ else e) := hO
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hO'
      have vR : v ∈ Rg := by simp [hRg, ReplayTable.chordOld, hv]
      refine Or.inl ⟨v, sub.subset vR, rfl, ?_⟩
      refine portWords_rename _ m m' v fun p hp => ?_
      show macroWord m' (if p.1 = n.u then n.e₁ else p.1) = macroWord m p.1
      have pO : p.1 ∈ IO ++ (IO ++ [n.u, n.w]) :=
        Oports.subset (List.mem_flatMap.mpr ⟨v, hv, List.mem_map_of_mem hp⟩)
      by_cases pu : p.1 = n.u
      · rw [ite_eq_left pu, keptBd n.e₁ e₁Bd, we₁, pu]
      · rw [ite_eq_right pu]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at pO
        rcases pO with h | h | h | h
        · exact nIO p.1 h
        · exact nIO p.1 h
        · exact absurd h pu
        · rw [h, nw]
    · exact Or.inr (P.corner m' _ _ _ _)
    · -- the unfolded segment
      refine Or.inr (T.unfoldNodes_typed R P m' e₀ aW (by rw [prog]; exact empty) (by rw [prog]; exact he₀)
        (by rw [prog]; exact haW) n.a n.w n.c n.e₃ ((t₁ :: rest).map SegTerm.xOut) ?_ ?_ ?_ v' hU)
      · intro t ht
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
        exact (nseg t₀ ht₀).2
      · intro t ht
        rw [← List.map_dropLast] at ht
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
        exact (ndrop t₀ ht₀).2
      · rw [keptBd n.e₃ e₃Bd, we₃, prog]

end ReplayTable

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The move on a white bigon read as one chord is a typed step** (Theorem 14.10 and Lemmas 14.23 and 14.34), in a
written state: the renaming, the appended empty word and the writer of the chord. -/
theorem tag3WriteChord_typed (R : RouteTyping) (P : T.PhysicalOne R) (base : ℕ)
    (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    TypedStep T R m (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) := by
  obtain ⟨⟨-, qB, -, -⟩, -, -, -⟩ := b.byShore W.coloured W.shored
  obtain ⟨wf₀, last, sub, freshSeg, rxX, ryY, segNd⟩ := chordSeg_writer T W b base below mod C
  obtain ⟨inj, -, -, -, -⟩ := chordRename_written T W b base mod
  obtain ⟨-, -, -, -, wu, we₁, -, we₃, -⟩ := chordPrepared_words T W b base below mod C
  have he₃ : e₃ ∈ m.2.1.map Prod.fst :=
    W.stemNames qB e₃ (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs]))
  have we₃w : macroWord m e₃ = macroWord m w :=
    ((W.chains _ qB).2 (w, e₃, legName (M.name (M.bigonQ d)), false)
      (by rw [C.stemQ]; exact List.mem_singleton_self _)).1
  set σ := chordRename M fringe base d with hσ
  set m₀ := chordPrepared M fringe base d m with hm₀
  have wfR : (m.rename σ).WellFormed := Macro.wellFormed_rename m W.wf _ inj
  have hlen : m₀.1.length = m.1.length + 1 := by
    show (m.1 ++ [WordNode.empty]).length = m.1.length + 1
    simp
  have empty : m₀.1.word m.1.length = [] := by
    show (m.1 ++ [WordNode.empty]).word m.1.length = []
    exact WordProgram.word_snoc_empty m.1
  have addr := Macro.address_lt m W.wf e₃ he₃
  have hW : m₀.1.word (m.address e₃) = macroWord m w := by
    show (m.1 ++ [WordNode.empty]).word (m.address e₃) = macroWord m w
    rw [WordProgram.word_append m.1 _ addr, ← we₃w]
    rfl
  have s₃ := T.tag3WriteChordSeg_typed R P m₀ wf₀ ((legs (M.vertex (M.bigonP d))).map σ)
    ((legs (M.vertex (M.bigonQ d))).map σ) IO Oold (chordNamesOf M hostIn root d e₁ u w e₃ base) m.1.length
    (m.address e₃) empty (by omega) (by omega) (liveTerm M base 0 (M.face (M.bigonQ d))) (chordRest M fringe base d)
    rfl last sub C.ports freshSeg rxX ryY segNd (we₃.trans hW.symm) (we₁.trans wu.symm)
  exact (typedStep_rename T R m σ inj).trans T ((typedStep_extendWords T R _ wfR [.empty]).trans T s₃)

end Chord

namespace ReplayTable

/-- **The state after the move on a white bigon read as one chord is route-typed** (Theorem 14.10 and Lemma 14.34),
from a route-typed written state, for every typing of the route whose physical labels are of list `1`. -/
theorem tag3StateChord_routeTyped (R : RouteTyping) (P : T.PhysicalOne R) (M : LiveMap) (s : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (h : s.RouteTyped T R) :
    (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).RouteTyped T R :=
  routeTyped_of_typedStep T R s _ h W.wf
    (tag3WriteChord_typed T W b R P s.freshBase (fun _ hx => s.drawingName_lt_freshBase hx) s.freshBase_mod C)

end ReplayTable

end SymPlGH.Record.Direct
