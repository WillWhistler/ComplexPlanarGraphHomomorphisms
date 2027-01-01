module

public import SymPlGH.Paper.Section14PlusRotSideChainHyps
public import SymPlGH.Paper.Section14RecordPlusCloseNode

/-!
# The two sides of the chain of a side of a rotated form expand (Lemma 14.43 with Lemma 14.36)

For a side of the map of a rotated form that is a map `β`, both expressions compared in the chain of the side have
expansions over the program of the expansion, so that their summed terms at the unit are defined:

* `typed_bendE_transF`: the transport of a bank current `M` past ports of nodes before the duals, with its two current
  legs bent, goes from `N^∨ Y` to `Y M^∨` (`N` the transported current);
* `typed_rotChainE`: the chain of the blocks of a nonempty list of such ports goes from the source of its inclusion
  followed by the string of the ports to that string followed by the target of its adjoint, where the inclusion, the
  adjoint and the seams go from and to the colour wires `A^∨ A` of the side;
* `rotSide_bendE_denC`, `rotSide_chain_denC`: at a side read from its strings (`SideSpec`), with its seams
  (`seamsOf`), under the hypotheses of the chain of a side (`RotSideHyps`) and the closure of the bank under
  transport, both summed terms at the unit are defined.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Paper.Section14Record.PlusCatalogue SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## Typed expressions expand -/

theorem CExpr.Typed.isSome {c : CExpr P.R.signature} {u v : List (Fin P.R.letters)}
    (h : CExpr.Typed P.X (Cat.plusProgram ws) c u v) : (CExpr.expandVars P.X (Cat.plusProgram ws) c).isSome := by
  obtain ⟨E, ps, h⟩ := h
  simp [h]

/-- **Where an expression expands, its summed term at the unit is defined.** -/
theorem denC_isSome_of_typed {d : ℕ} (Dt : PTData P.R.signature d) {c : CExpr P.R.signature}
    {u v : List (Fin P.R.letters)} (h : CExpr.Typed P.X (Cat.plusProgram ws) c u v) (ρ : Dt.H)
    (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) :
    ∃ x, Dt.denC P.X (Cat.plusProgram ws) ρ c α ks = some x := by
  obtain ⟨E, ps, h⟩ := h
  exact ⟨_, denC_of_expand Dt P.X (Cat.plusProgram ws) h⟩

/-! ## The leaves, their cups and caps -/

theorem typed_leafId {a : Letter} (ha : a ∈ Cat.letters) :
    CExpr.Typed P.X (Cat.plusProgram ws) (.identity (Cat.leafAddr ws a, false)) [P.X.letterOf a]
      [P.X.letterOf a] := by
  have h := portW_leaf (Cat := Cat) (ws := ws) ha false
  have e : ((a.1, false != a.2) : Letter) = a := by cases a; simp
  rw [e] at h
  exact typed_congr (typed_identity _) h h

theorem typed_leafCup {a : Letter} (ha : a ∈ Cat.letters) :
    CExpr.Typed P.X (Cat.plusProgram ws) (.cup (Cat.leafAddr ws a, false)) []
      [P.X.letterOf a, P.X.letterOf (a.1, !a.2)] := by
  have hw : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false) = [a] := by
    simp [portWordAt, Cat.word_leafAddr ws a ha]
  have hs : (P.X.cup (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false))).isSome :=
    Cat.cup_some _ (by rw [hw]; simpa using ha)
  refine typed_congr (typed_cup _ hs) rfl ?_
  rw [hw]
  simp [WordNode.dualWord]

theorem typed_leafCap {a : Letter} (ha : a ∈ Cat.letters) :
    CExpr.Typed P.X (Cat.plusProgram ws) (.cap (Cat.leafAddr ws a, false))
      [P.X.letterOf (a.1, !a.2), P.X.letterOf a] [] := by
  have hw : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false) = [a] := by
    simp [portWordAt, Cat.word_leafAddr ws a ha]
  have hs : (P.X.cap (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false))).isSome :=
    Cat.cap_some _ (by rw [hw]; simpa using ha)
  refine typed_congr (typed_cap _ hs) ?_ rfl
  rw [hw]
  simp [WordNode.dualWord]

/-! ## The transport with its current legs bent -/

/-- **An expression `Y M → N Y` with its two current legs bent goes from `N^∨ Y` to `Y M^∨`.** -/
theorem typed_bendE {D : List (ℕ × Bool)} {N M : ℕ} {x : CExpr P.R.signature}
    (hx : CExpr.Typed P.X (Cat.plusProgram ws) x (Cat.pw ws D ++ [P.X.letterOf (M, false)])
      (P.X.letterOf (N, false) :: Cat.pw ws D))
    (hN : (N, false) ∈ Cat.letters) (hM : (M, false) ∈ Cat.letters) :
    CExpr.Typed P.X (Cat.plusProgram ws) (bendE Cat ws D N M x)
      (P.X.letterOf (N, true) :: Cat.pw ws D) (Cat.pw ws D ++ [P.X.letterOf (M, true)]) := by
  have hNt : (N, true) ∈ Cat.letters := by simpa using Cat.letters_dual _ hN
  have hMt : (M, true) ∈ Cat.letters := by simpa using Cat.letters_dual _ hM
  have t1 := typed_tensor (typed_leafId (ws := ws) hNt)
    (typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) D) (typed_leafCup (ws := ws) hM))
  have t2 := typed_tensor (typed_leafId (ws := ws) hNt) (typed_tensor hx (typed_leafId (ws := ws) hMt))
  have t3 := typed_tensor (typed_leafCap (ws := ws) hN)
    (typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) D) (typed_leafId (ws := ws) hMt))
  simp only [Bool.not_false] at t1 t3
  exact typed_congr (typed_comp t1 (typed_comp (typed_congr t2 (by simp) rfl) (typed_congr t3 (by simp) rfl)))
    (by simp) (by simp)

/-- **The transport of a bank current past ports before the duals, with its current legs bent, expands**: from
`N^∨ Y` to `Y M^∨`, `N` the transported current. -/
theorem typed_bendE_transF (hcl : Cat.BankClosed) {D : List (ℕ × Bool)} {N M : ℕ} (hD : ∀ q ∈ D, Cat.PortOK ws q)
    (hM : Cat.bank M) (htr : Cat.trF ws D M = N) :
    CExpr.Typed P.X (Cat.plusProgram ws) (bendE Cat ws D N M (Cat.transF ws D M))
      (P.X.letterOf (N, true) :: Cat.pw ws D) (Cat.pw ws D ++ [P.X.letterOf (M, true)]) := by
  subst htr
  exact typed_bendE (typed_transF hcl D M hD hM) (hcl [] _ (Cat.bank_trF (ws := ws) hcl D M hM)).2 (hcl [] M hM).2

/-! ## The ports of a rotation -/

theorem portOK_dualPorts_nodes {dimE : ℕ → ℕ} (hP : PieceHyps Cat ws dimE) {c₁ : List Item}
    (hc : c₁.all (itemIsNode ws) = true) : ∀ q ∈ dualPorts (Cat.ports ws c₁), Cat.PortOK ws q := by
  intro q hq
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  apply PlusCatalogue.portOK_flip
  simp only [PlusCatalogue.ports, List.mem_flatMap] at hp
  obtain ⟨it, hit, hp⟩ := hp
  have hn := List.all_eq_true.mp hc it hit
  cases it with
  | node i b =>
      simp only [itemIsNode, decide_eq_true_eq] at hn
      simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hp
      subst hp
      exact hP.portOK_flat hn b
  | wire a => simp [itemIsNode] at hn

/-! ## The crossings and the blocks of a side -/

theorem typed_colourId (s c : Bool) :
    CExpr.Typed P.X (Cat.plusProgram ws) (.identity (Cat.colourPort ws s c)) [P.X.letterOf (Cat.colourLetter s c)]
      [P.X.letterOf (Cat.colourLetter s c)] :=
  typed_congr (typed_identity _) (Cat.portW_colourPort ws s c) (Cat.portW_colourPort ws s c)

theorem typed_colourCup (s : Bool) :
    CExpr.Typed P.X (Cat.plusProgram ws) (.cup (Cat.colourPort ws s false)) []
      [P.X.letterOf (Cat.colourLetter s false), P.X.letterOf (Cat.colourLetter s true)] := by
  have h := typed_leafCup (ws := ws) (Cat.colourLetter_mem s false)
  refine typed_congr h rfl ?_
  simp [PlusCatalogue.colourLetter]

theorem typed_colourCap (s : Bool) :
    CExpr.Typed P.X (Cat.plusProgram ws) (.cap (Cat.colourPort ws s false))
      [P.X.letterOf (Cat.colourLetter s true), P.X.letterOf (Cat.colourLetter s false)] [] := by
  have h := typed_leafCap (ws := ws) (Cat.colourLetter_mem s false)
  refine typed_congr h ?_ rfl
  simp [PlusCatalogue.colourLetter]

/-- **The dual colour passing a string of ports from its left** goes from `A^∨ Y` to `Y A^∨`. -/
theorem typed_crossDualExpr (hl : Cat.WordsListed ws) (s : Bool) (ps : List (ℕ × Bool))
    (hps : ∀ q ∈ ps, Cat.PortOK ws q) :
    CExpr.Typed P.X (Cat.plusProgram ws) (crossDualExpr Cat ws s ps)
      (P.X.letterOf (Cat.colourLetter s true) :: Cat.pw ws ps)
      (Cat.pw ws ps ++ [P.X.letterOf (Cat.colourLetter s true)]) := by
  have t1 := typed_tensor (typed_colourId (Cat := Cat) (ws := ws) s true)
    (typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) ps) (typed_colourCup (ws := ws) s))
  have t2 := typed_tensor (typed_colourId (Cat := Cat) (ws := ws) s true)
    (typed_tensor (typed_crossLeft hl s ps hps) (typed_colourId (Cat := Cat) (ws := ws) s true))
  have t3 := typed_tensor (typed_colourCap (ws := ws) s)
    (typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) ps) (typed_colourId (Cat := Cat) (ws := ws) s true))
  exact typed_congr (typed_comp t1 (typed_comp (typed_congr t2 (by simp) rfl) (typed_congr t3 (by simp) rfl)))
    (by simp) (by simp)

/-- **The block of a port** goes from the source of its inclusion followed by the string of the port to that string
followed by the target of its adjoint, where the inclusion ends and the adjoint starts at the colour wires `A^∨ A`. -/
theorem typed_rotBlockE (hl : Cat.WordsListed ws) (s : Bool) {incl adj : Piece P} {q : ℕ × Bool}
    (hq : Cat.PortOK ws q) {I O : List (Fin P.R.letters)}
    (hi : CExpr.Typed P.X (Cat.plusProgram ws) incl.expr I
      [P.X.letterOf (Cat.colourLetter s true), P.X.letterOf (Cat.colourLetter s false)])
    (ha : CExpr.Typed P.X (Cat.plusProgram ws) adj.expr
      [P.X.letterOf (Cat.colourLetter s true), P.X.letterOf (Cat.colourLetter s false)] O) :
    CExpr.Typed P.X (Cat.plusProgram ws) (rotBlockE Cat ws s incl adj q) (I ++ Cat.pw ws [q])
      (Cat.pw ws [q] ++ O) := by
  have hq' : ∀ p ∈ [q], Cat.PortOK ws p := by simpa using hq
  have s1 := typed_tensor hi (typed_idPorts (Cat := Cat) (ws := ws) [q])
  have s2 := typed_tensor (typed_colourId (Cat := Cat) (ws := ws) s true) (typed_crossRight hl s [q] hq')
  have s3 := typed_tensor (typed_crossDualExpr hl s [q] hq') (typed_colourId (Cat := Cat) (ws := ws) s false)
  have s4 := typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) [q]) ha
  exact typed_comp s1 (typed_congr (typed_comp s2 (typed_congr (typed_comp s3 (typed_congr s4 (by simp) rfl))
    (by simp) rfl)) (by simp) rfl)

/-- A seam of a side `s` whose inclusion goes from a string to the colour wires `A^∨ A` and whose adjoint goes back. -/
def SeamTyped (s : Bool) (o : Option (RotSide P)) : Prop :=
  ∃ sm W, o = some sm ∧
    CExpr.Typed P.X (Cat.plusProgram ws) sm.incl.expr W
      [P.X.letterOf (Cat.colourLetter s true), P.X.letterOf (Cat.colourLetter s false)] ∧
    CExpr.Typed P.X (Cat.plusProgram ws) sm.adj.expr
      [P.X.letterOf (Cat.colourLetter s true), P.X.letterOf (Cat.colourLetter s false)] W

/-- **The chain of a side** past a nonempty list of ports before the duals, with at least one seam fewer than ports, goes
from the source of its inclusion followed by the string of the ports to that string followed by the target of its
adjoint. -/
theorem typed_rotChainE (hl : Cat.WordsListed ws) (s : Bool) :
    ∀ (ps : List (ℕ × Bool)) (incl adj : Piece P) (ss : List (Option (RotSide P))) (I O : List (Fin P.R.letters)),
      ps ≠ [] → (∀ q ∈ ps, Cat.PortOK ws q) → ps.length ≤ ss.length + 1 →
      (∀ o ∈ ss, SeamTyped (Cat := Cat) (ws := ws) s o) →
      CExpr.Typed P.X (Cat.plusProgram ws) incl.expr I
        [P.X.letterOf (Cat.colourLetter s true), P.X.letterOf (Cat.colourLetter s false)] →
      CExpr.Typed P.X (Cat.plusProgram ws) adj.expr
        [P.X.letterOf (Cat.colourLetter s true), P.X.letterOf (Cat.colourLetter s false)] O →
      CExpr.Typed P.X (Cat.plusProgram ws) (rotChainE Cat ws s incl ss adj ps) (I ++ Cat.pw ws ps)
        (Cat.pw ws ps ++ O)
  | [], _, _, _, _, _, h, _, _, _, _, _ => absurd rfl h
  | [q], incl, adj, ss, I, O, _, hps, _, _, hi, ha => by
      rw [rotChainE]
      exact typed_rotBlockE hl s (hps q List.mem_cons_self) hi ha
  | q :: q' :: rest, incl, adj, [], I, O, _, _, hlen, _, _, _ => by simp at hlen
  | q :: q' :: rest, incl, adj, o :: ss, I, O, _, hps, hlen, hss, hi, ha => by
      obtain ⟨sm, W, rfl, hsi, hsa⟩ := hss o List.mem_cons_self
      rw [rotChainE]
      have b := typed_rotBlockE hl s (hps q List.mem_cons_self) hi hsa
      have c1 := typed_tensor b (typed_idPorts (Cat := Cat) (ws := ws) (q' :: rest))
      have ih := typed_rotChainE hl s (q' :: rest) sm.incl adj ss W O (List.cons_ne_nil _ _)
        (fun p hp => hps p (List.mem_cons_of_mem _ hp)) (by simp at hlen ⊢; omega)
        (fun o' ho' => hss o' (List.mem_cons_of_mem _ ho')) hsi ha
      have c2 := typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) [q]) ih
      refine typed_congr (typed_comp c1 (typed_congr c2 (by simp [PlusCatalogue.pw]) rfl)) ?_ ?_
      · simp [PlusCatalogue.pw]
      · simp [PlusCatalogue.pw]

/-! ## The sides and seams read from the strings -/

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The legs of the node of a side are typed** where they are a reader at the source of each inclusion and
identities elsewhere (`RotSideHyps.legs`). -/
theorem typed_leg_of_legs {i : ℕ} (h : ∀ j o a, leg i j o a =
      if j < 2 ∧ o = 0 then .read (P.X.letterOf a) else .identity (Cat.leafAddr ws a, false)) :
    ∀ j o a, a ∈ Cat.letters →
      CExpr.Typed P.X (Cat.plusProgram ws) (leg i j o a) [P.X.letterOf a] [P.X.letterOf a] := by
  intro j o a ha
  rw [h]
  split
  · exact typed_read _
  · exact typed_leafId ha

theorem colourPair_map (s : Bool) : (colourPair Cat s).map P.X.letterOf =
    [P.X.letterOf (Cat.colourLetter s true), P.X.letterOf (Cat.colourLetter s false)] := rfl

variable {leg}

/-- The inclusion of a wire at the node `i`, with its legs, goes from the string of the wire to `A^∨ A`. -/
theorem typed_occAt_inclusion {i : ℕ} (hleg : ∀ j o a, a ∈ Cat.letters →
      CExpr.Typed P.X (Cat.plusProgram ws) (leg i j o a) [P.X.letterOf a] [P.X.letterOf a])
    {j : ℕ} {s : Bool} {c : Letter} {x : CExpr P.R.signature}
    (h : Cat.occAt ws leg i j (Cat.inclusion s c) (Cat.wl c) (colourPair Cat s) = some x) :
    CExpr.Typed P.X (Cat.plusProgram ws) x ((Cat.wl c).map P.X.letterOf)
      [P.X.letterOf (Cat.colourLetter s true), P.X.letterOf (Cat.colourLetter s false)] := by
  simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at h
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨hin, hout⟩ := Cat.inclusion_words s c k hk
  exact typed_wrapOcc (leg i j) (hleg j) k _ _ (Cat.wl_listed c)
    (by simp [colourPair, Cat.colourLetter_mem]) hin (by simp [hout, colourPair, PlusCatalogue.colourLetter])

/-- The adjoint of the inclusion of a wire at the node `i`, with its legs, goes from `A^∨ A` to the string of the
wire. -/
theorem typed_occAt_inclusionAdj {i : ℕ} (hleg : ∀ j o a, a ∈ Cat.letters →
      CExpr.Typed P.X (Cat.plusProgram ws) (leg i j o a) [P.X.letterOf a] [P.X.letterOf a])
    {j : ℕ} {s : Bool} {c : Letter} {x : CExpr P.R.signature}
    (h : Cat.occAt ws leg i j (Cat.inclusionAdj s c) (colourPair Cat s) (Cat.wl c) = some x) :
    CExpr.Typed P.X (Cat.plusProgram ws) x
      [P.X.letterOf (Cat.colourLetter s true), P.X.letterOf (Cat.colourLetter s false)]
      ((Cat.wl c).map P.X.letterOf) := by
  simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at h
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨hin, hout⟩ := Cat.inclusionAdj_words s c k hk
  exact typed_wrapOcc (leg i j) (hleg j) k _ _ (by simp [colourPair, Cat.colourLetter_mem]) (Cat.wl_listed c)
    (by simp [hin, colourPair, PlusCatalogue.colourLetter]) hout

/-- **A seam at the node `i` is typed.** -/
theorem seamTyped_of_seamAt {i ji ja : ℕ} (hleg : ∀ j o a, a ∈ Cat.letters →
      CExpr.Typed P.X (Cat.plusProgram ws) (leg i j o a) [P.X.letterOf a] [P.X.letterOf a])
    {s : Bool} {M : ℕ} {sm : RotSide P} (h : seamAt Cat ws leg cands i ji ja s M = some sm) :
    SeamTyped (Cat := Cat) (ws := ws) s (some sm) := by
  simp only [seamAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨c, -, a, ha, e, he, rfl⟩ := h
  exact ⟨_, _, rfl, typed_occAt_inclusion hleg he, typed_occAt_inclusionAdj hleg ha⟩

theorem seamSide_some {i ji ja m : ℕ} {D : List (ℕ × Bool)} {sp : RotSide P} {o : Option (RotSide P)}
    (h : seamSide Cat ws leg cands i ji ja m D (some sp) = some o) :
    ∃ sm, o = some sm ∧ seamAt Cat ws leg cands i ji ja sp.side (Cat.trF ws (D.drop m) (sideCur sp)) = some sm := by
  simp only [seamSide, Option.map_eq_some_iff] at h
  obtain ⟨sm, hsm, rfl⟩ := h
  exact ⟨sm, rfl, hsm⟩

theorem seamsOf_spec {i : ℕ} {oR oL : Option (RotSide P)} {D : List (ℕ × Bool)} :
    ∀ (m k : ℕ) (l : List (Option (RotSide P) × Option (RotSide P))),
      seamsOf Cat ws leg cands i oR oL D m k = some l →
      l.length = k ∧ ∀ e ∈ l, ∃ m', seamSide Cat ws leg cands i 0 3 m' D oR = some e.1 ∧
        seamSide Cat ws leg cands i 1 2 m' D oL = some e.2
  | m, 0, l, h => by
      simp only [seamsOf, Option.some.injEq] at h
      subst h
      simp
  | m, k + 1, l, h => by
      simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨sR, hR, sL, hL, l', hl', rfl⟩ := h
      obtain ⟨hlen, hmem⟩ := seamsOf_spec (m + 1) k l' hl'
      refine ⟨by simp [hlen], fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨m, hR, hL⟩
      · exact hmem e he

/-- The current of the target of a side read from its strings is a bank current. -/
theorem sideSpec_bank {K : RecordKit} {i ji ja : ℕ} {Yf uS uT : Word} {sp : RotSide P} {M : ℕ}
    (h : SideSpec Cat ws leg K i ji ja Yf uS uT (some sp)) (hM : sp.adj.tgt = [(M, true)]) : Cat.bank M := by
  obtain ⟨a, b, N, x, y, -, -, -, -, -, hb, -, hwb, -, -, rfl⟩ := h
  simp only at hM
  rw [hwb] at hM
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hM
  rw [← hM]
  exact hb

/-- The inclusion and the adjoint of a side read from its strings are typed, from and to the colour wires of the
side. -/
theorem sideSpec_typed {K : RecordKit} {i ji ja : ℕ} {Yf uS uT : Word} {sp : RotSide P}
    (hleg : ∀ j o a, a ∈ Cat.letters →
      CExpr.Typed P.X (Cat.plusProgram ws) (leg i j o a) [P.X.letterOf a] [P.X.letterOf a])
    (h : SideSpec Cat ws leg K i ji ja Yf uS uT (some sp)) :
    CExpr.Typed P.X (Cat.plusProgram ws) sp.incl.expr (sp.incl.src.map P.X.letterOf)
        [P.X.letterOf (Cat.colourLetter sp.side true), P.X.letterOf (Cat.colourLetter sp.side false)] ∧
      CExpr.Typed P.X (Cat.plusProgram ws) sp.adj.expr
        [P.X.letterOf (Cat.colourLetter sp.side true), P.X.letterOf (Cat.colourLetter sp.side false)]
        (sp.adj.tgt.map P.X.letterOf) := by
  obtain ⟨a, b, N, x, y, -, -, -, -, -, -, -, -, hx, hy, rfl⟩ := h
  exact ⟨typed_occAt_inclusion hleg hx, typed_occAt_inclusionAdj hleg hy⟩

/-! ## The two sides of the chain of a side -/

/-- **The transport of a side with its current legs bent expands**: for the ports `dualPorts (ports c₁)` of items
that are nodes of the program, a bank current `M` and its transport `N`. -/
theorem typed_rotSide_bendE {dimE : ℕ → ℕ} (hP : PieceHyps Cat ws dimE) (hcl : Cat.BankClosed) {c₁ : List Item}
    (hc : c₁.all (itemIsNode ws) = true) {N M : ℕ} (hM : Cat.bank M)
    (htr : Cat.trF ws (dualPorts (Cat.ports ws c₁)) M = N) :
    CExpr.Typed P.X (Cat.plusProgram ws)
      (bendE Cat ws (dualPorts (Cat.ports ws c₁)) N M (Cat.transF ws (dualPorts (Cat.ports ws c₁)) M))
      (P.X.letterOf (N, true) :: Cat.pw ws (dualPorts (Cat.ports ws c₁)))
      (Cat.pw ws (dualPorts (Cat.ports ws c₁)) ++ [P.X.letterOf (M, true)]) :=
  typed_bendE_transF hcl (portOK_dualPorts_nodes hP hc) hM htr

/-- **The chain of a side read from its strings expands**, with the seams of its position: from the source of its
inclusion followed by the string of the ports `rotPorts c₁` to that string followed by the target of its adjoint. -/
theorem typed_rotSide_chain {dimE : ℕ → ℕ} (hP : PieceHyps Cat ws dimE) {i : ℕ}
    (hleg : ∀ j o a, a ∈ Cat.letters →
      CExpr.Typed P.X (Cat.plusProgram ws) (leg i j o a) [P.X.letterOf a] [P.X.letterOf a])
    {K : RecordKit} (isR : Bool) {c₁ : List Item} (hc : c₁.all (itemIsNode ws) = true) {uS uT : Word}
    {sp : RotSide P} {ss : List (Option (RotSide P))} {oO : Option (RotSide P)}
    {sp' : List (Option (RotSide P) × Option (RotSide P))}
    (hS : SideSpec Cat ws leg K i (if isR then 0 else 1) (if isR then 3 else 2)
      (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) uS uT (some sp))
    (hseams : seamsOf Cat ws leg cands i (if isR then some sp else oO) (if isR then oO else some sp)
      (rotPorts Cat ws c₁) 1 ((rotPorts Cat ws c₁).length - 1) = some sp')
    (hss : ss = sp'.map (if isR then Prod.fst else Prod.snd)) :
    CExpr.Typed P.X (Cat.plusProgram ws) (rotChainE Cat ws sp.side sp.incl ss sp.adj (rotPorts Cat ws c₁))
      (sp.incl.src.map P.X.letterOf ++ Cat.pw ws (rotPorts Cat ws c₁))
      (Cat.pw ws (rotPorts Cat ws c₁) ++ sp.adj.tgt.map P.X.letterOf) := by
  obtain ⟨hlen, hmem⟩ := seamsOf_spec cands _ _ sp' hseams
  obtain ⟨hi, ha⟩ := sideSpec_typed hleg hS
  refine typed_rotChainE hP.listed sp.side _ sp.incl sp.adj ss _ _ (rotPorts_ne_nil Cat ws c₁) (portOK_rotPorts hP c₁ hc)
    (by rw [hss, List.length_map, hlen]; omega) ?_ hi ha
  intro o ho
  rw [hss, List.mem_map] at ho
  obtain ⟨e, he, rfl⟩ := ho
  obtain ⟨m', hR, hL⟩ := hmem e he
  cases isR
  · obtain ⟨sm, hsm, hat⟩ := seamSide_some cands hL
    simp only [Bool.false_eq_true, ite_false] at hsm ⊢
    rw [hsm]
    exact seamTyped_of_seamAt cands hleg hat
  · obtain ⟨sm, hsm, hat⟩ := seamSide_some cands hR
    simp only [ite_true] at hsm ⊢
    rw [hsm]
    exact seamTyped_of_seamAt cands hleg hat

variable {d : ℕ}

/-- **The summed term at the unit of the transport of a side with its current legs bent is defined** (Lemma 14.43
with Lemma 14.36), under the hypotheses of the chain of a side, the closure of the bank under transport, for a side
read from its strings applied at `(N, true)` with the target `(M, true)`, `N` the transport of `M` past the ports. -/
theorem rotSide_bendE_denC {Dt : PTData P.R.signature d} {listOne : Fin d} {dimE : ℕ → ℕ} {i : ℕ}
    (h : RotSideHyps Cat ws leg Dt listOne dimE i) (hcl : Cat.BankClosed) {K : RecordKit} {ji ja : ℕ}
    {c₁ : List Item} (hc : c₁.all (itemIsNode ws) = true) {uS uT : Word} {sp : RotSide P} {N M : ℕ}
    (hS : SideSpec Cat ws leg K i ji ja (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) uS uT (some sp))
    (hM : sp.adj.tgt = [(M, true)]) (htr : Cat.trF ws (dualPorts (Cat.ports ws c₁)) M = N) (ρ : Dt.H)
    (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) :
    ∃ x, Dt.denC P.X (Cat.plusProgram ws) ρ
      (bendE Cat ws (dualPorts (Cat.ports ws c₁)) N M (Cat.transF ws (dualPorts (Cat.ports ws c₁)) M)) α ks =
        some x :=
  denC_isSome_of_typed Dt (typed_rotSide_bendE h.pieces hcl hc (sideSpec_bank hS hM) htr) ρ α ks

/-- **The summed term at the unit of the chain of a side is defined** (Lemma 14.43 with Lemma 14.36), under the
hypotheses of the chain of a side, for a side read from its strings with the seams of its position. -/
theorem rotSide_chain_denC {Dt : PTData P.R.signature d} {listOne : Fin d} {dimE : ℕ → ℕ} {i : ℕ}
    (h : RotSideHyps Cat ws leg Dt listOne dimE i) {K : RecordKit} (isR : Bool) {c₁ : List Item}
    (hc : c₁.all (itemIsNode ws) = true) {uS uT : Word} {sp : RotSide P} {ss : List (Option (RotSide P))}
    {oO : Option (RotSide P)} {sp' : List (Option (RotSide P) × Option (RotSide P))}
    (hS : SideSpec Cat ws leg K i (if isR then 0 else 1) (if isR then 3 else 2)
      (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) uS uT (some sp))
    (hseams : seamsOf Cat ws leg cands i (if isR then some sp else oO) (if isR then oO else some sp)
      (rotPorts Cat ws c₁) 1 ((rotPorts Cat ws c₁).length - 1) = some sp')
    (hss : ss = sp'.map (if isR then Prod.fst else Prod.snd)) (ρ : Dt.H) (α : PlusVarKey → Option (Fin d))
    (ks : List PlusVarKey) :
    ∃ y, Dt.denC P.X (Cat.plusProgram ws) ρ (rotChainE Cat ws sp.side sp.incl ss sp.adj (rotPorts Cat ws c₁)) α ks =
      some y :=
  denC_isSome_of_typed Dt (typed_rotSide_chain cands h.pieces (typed_leg_of_legs leg h.legs) isR hc hS hseams hss)
    ρ α ks

end SymPlGH.Paper.Section14Composite
