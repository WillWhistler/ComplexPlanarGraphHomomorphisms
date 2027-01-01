module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesSetup

/-!
# The vertex trees after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`)

After the pass at `k` the vertex records of the state match the vertex trees of the record after the pass
(`PassAt.next_verts`): the tree of the vertex of `k` has the strip of the pass in place of the leaf of `k`, and the
record tree of that vertex stands for its old tree of the diagram with the strip joined above the leaf
(`PassAt.toCTree_main`), so the two match again (`CTree.Matches.growAt'`); the other trees have neither the corner
leaf of `k` nor the key of the crossing of the pass nor a key of the moved stretch, and stand for their old trees
(`PassAt.toCTree_other`).

* `PassAt.nm'`: the naming after the pass.
* `PassAt.join`: the crossing of the pass joins the strip of the pass under it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Lists -/

/-- Members of the two parts of a list, the images joined without repetition, share no element of their images. -/
theorem not_mem_flatMap_append_nodup {α β : Type} {f : α → List β} {A B : List α} (h : ((A ++ B).flatMap f).Nodup)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) {x : β} (hxa : x ∈ f a) (hxb : x ∈ f b) : False := by
  rw [List.flatMap_append, List.nodup_append] at h
  exact h.2.2 x (List.mem_flatMap.mpr ⟨a, ha, hxa⟩) x (List.mem_flatMap.mpr ⟨b, hb, hxb⟩) rfl

/-- A list whose members have nonempty images joined without repetition has no repetition. -/
theorem nodup_of_flatMap_nodup {α β : Type} {f : α → List β} (hne : ∀ a, f a ≠ []) :
    ∀ {L : List α}, (L.flatMap f).Nodup → L.Nodup
  | [], _ => List.nodup_nil
  | c :: L, h => by
      rw [List.flatMap_cons, List.nodup_append] at h
      refine List.nodup_cons.mpr ⟨fun hc => ?_, nodup_of_flatMap_nodup hne h.2.1⟩
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (f c) (hne c)
      exact h.2.2 x hx x (List.mem_flatMap.mpr ⟨c, hc, hx⟩) rfl

/-- Replacing one member of a list without repetition. -/
theorem map_replace_split {α : Type} [DecidableEq α] {x x' : α} {pre post : List α} (hx : x ∉ pre ++ post) :
    (pre ++ x :: post).map (fun v => if v = x then x' else v) = pre ++ x' :: post := by
  have hpre : pre.map (fun v => if v = x then x' else v) = pre := by
    conv_rhs => rw [← List.map_id pre]
    refine List.map_congr_left fun v hv => ?_
    have : v ≠ x := fun e => hx (List.mem_append_left _ (e ▸ hv))
    simp [this]
  have hpost : post.map (fun v => if v = x then x' else v) = post := by
    conv_rhs => rw [← List.map_id post]
    refine List.map_congr_left fun v hv => ?_
    have : v ≠ x := fun e => hx (List.mem_append_right _ (e ▸ hv))
    simp [this]
  simp only [List.map_append, List.map_cons, hpre, hpost, ↓reduceIte]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

namespace PassAt

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}

/-- **The naming after the pass**, the old legs of the moved stretch read on the state. -/
def nm' (_P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys) : Naming :=
  passNaming nm (r.passKey (e k).val) (passOldLen r.program (r.passFound (e k).val))
    ((r.passWy (e k).val).1.word (r.passWy (e k).val).2).length (intervalKeys (r.passFz (e k).val))
    (intervalLegs (st.fringes (st.S.left k))) yf ys

variable (P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys)
include P

/-- The strip of the pass. -/
def passStrip (_P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys) : Word × List ℕ × List ℕ :=
  (WordNode.dualWord (intervalWord Kt (st.fringes (st.S.left k))), intervalLegs (st.fringes (st.S.left k)),
    ys.reverse)

/-- The string of the pieces written. -/
theorem wy_word : (r.passWy (e k).val).1.word (r.passWy (e k).val).2 = intervalWord Kt (st.fringes (st.S.left k)) := by
  rw [P.word_eq]; exact (passWy_facts P.stage P.spot).2.2.2.1

theorem ys_length : ys.length = (intervalWord Kt (st.fringes (st.S.left k))).length := by
  have := congrArg List.length P.names.2.1
  simp only [List.length_map] at this
  exact this

theorem strip_sides : SidesOK [P.passStrip] := by
  intro y hy
  rw [List.mem_singleton] at hy
  subst hy
  simp only [passStrip, WordNode.dualWord, List.length_map, List.length_reverse]
  exact ⟨P.word_length.symm, P.ys_length⟩

theorem strip_ne : P.passStrip.1 ≠ [] := by
  simp only [passStrip, WordNode.dualWord, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
  exact P.word_ne

/-- **The crossing of the pass joins the strip of the pass.** -/
theorem join : ∃ more, r.passWs (e k).val = r.program ++ more ∧
    PassJoin r.program (r.program ++ more) nm P.nm' (r.passKey (e k).val) (r.passNode (e k).val)
      (passInvOf (r.passFound (e k).val)) P.passStrip.1 P.passStrip.2.1 P.passStrip.2.2
      ((r.passFound (e k).val).map (·.2.1)) := by
  obtain ⟨⟨m₁, hm₁⟩, -, hY, -, -⟩ := passWy_facts P.stage P.spot
  have hp : ∀ x ∈ r.passFound (e k).val, x.2.1 < r.program.length := by
    intro x hx
    obtain ⟨-, -, -, -, h⟩ := passFound_spec P.stage (Option.mem_def.mp hx)
    exact h
  have hw := P.wy_word
  have hlen : (intervalLegs (st.fringes (st.S.left k))).length =
      ((r.program ++ m₁).word (r.passWy (e k).val).2).length := by
    rw [← hm₁, hw]; exact P.word_length.symm
  have hlys : ys.length = ((r.program ++ m₁).word (r.passWy (e k).val).2).length := by
    rw [← hm₁, hw]; exact P.ys_length
  have hJ := passCrossing_join r.program m₁ (r.passWy (e k).val).2 r.keyBound (r.passFound (e k).val) hp nm
    (intervalKeys (r.passFz (e k).val)) (intervalLegs (st.fringes (st.S.left k))) yf ys hlen hlys
  have hpc : r.passPc (e k).val = passCrossing (r.program ++ m₁) (r.passWy (e k).val).2 r.keyBound
      (r.passFound (e k).val) := by
    unfold Record.passPc; rw [hm₁]
  obtain ⟨more, hmore⟩ := P.ws_ext
  refine ⟨more, hmore, ?_⟩
  have e₁ : r.passWs (e k).val = (passCrossing (r.program ++ m₁) (r.passWy (e k).val).2 r.keyBound
      (r.passFound (e k).val)).1 := by unfold Record.passWs; rw [hpc]
  have e₂ : r.passKey (e k).val = (passCrossing (r.program ++ m₁) (r.passWy (e k).val).2 r.keyBound
      (r.passFound (e k).val)).2.1 := by unfold Record.passKey; rw [hpc]
  have e₃ : r.passNode (e k).val = (passCrossing (r.program ++ m₁) (r.passWy (e k).val).2 r.keyBound
      (r.passFound (e k).val)).2.2.1 := by unfold Record.passNode; rw [hpc]
  rw [← hmore, e₁, e₂, e₃]
  have hs : P.passStrip = (WordNode.dualWord ((r.program ++ m₁).word (r.passWy (e k).val).2),
      intervalLegs (st.fringes (st.S.left k)), ys.reverse) := by
    rw [← hm₁, hw]; rfl
  rw [hs]
  have hn : P.nm' = passNaming nm (passCrossing (r.program ++ m₁) (r.passWy (e k).val).2 r.keyBound
      (r.passFound (e k).val)).2.1 (passOldLen r.program (r.passFound (e k).val))
      ((r.program ++ m₁).word (r.passWy (e k).val).2).length (intervalKeys (r.passFz (e k).val))
      (intervalLegs (st.fringes (st.S.left k))) yf ys := by
    unfold nm'; rw [← e₂, ← hm₁]
  rw [hn]
  exact hJ

end PassAt

end SymPlGH.Paper.Section14Record
