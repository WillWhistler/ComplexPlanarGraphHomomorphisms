module

public import SymPlGH.Paper.Section14RecordMoveWBClearCanonPassDenotes

/-!
# The data of the pass on the canonical cleaned state (proof of Theorem 14.10, `Clearing`)

`PassAt.of_canon`: the data of the pass of the corner `k` on a marked state with the invariant, one face piece and
no ghost in the fringes along its black faces gives the data of the pass on its canonical cleaned state (`PassAt`,
on the vertex with its tree cleaned), for a record describing that state at the place of the pass.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- A list whose members carry pairwise disjoint nonempty lists has no repeated member. -/
theorem nodup_of_flatMap_cons {α β : Type} (f : α → β) (g : α → List β) :
    ∀ {l : List α}, (l.flatMap fun x => f x :: g x).Nodup → l.Nodup := by
  intro l h
  have hp := (List.nodup_flatMap.mp h).2
  refine hp.imp fun {a b} hab e => ?_
  subst e
  exact hab (List.mem_cons_self) (List.mem_cons_self)

/-- A leaf other than the marks survives the stripping of the marks. -/
theorem CTree.mem_leaves_stripMarks_of_ne {t : CTree} {c : ℕ} (h₁ : c ≠ markOne) (h₂ : c ≠ markTwo) (hc : c ∈ t.leaves) :
    c ∈ t.stripMarks.leaves := by
  unfold CTree.stripMarks
  have key : ∀ (m : ℕ) (u : CTree), c ≠ m → c ∈ u.leaves → c ∈ (u.substAt m (.copy .nil)).leaves := by
    intro m u hm hu
    rw [CTree.leaves_substAt]
    exact List.mem_flatMap.mpr ⟨c, hu, by simp [hm]⟩
  exact key _ _ h₂ (key _ _ h₁ hc)

/-- **The data of the pass on the canonical cleaned state.** -/
theorem PassAt.of_canon {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {s : OState Dt} {r₀ : Dt}
    {ds : List Dt} {T : CTree} {k : Dt} {yf ys : List ℕ} {pre post : List (VRec Dt)}
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (inv : StateInv Kt letters decs PM s)
    (hsup : Supply s.ltr) {ds₀ : List Dt} (hp : s.pieces = [.face ds₀])
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (hw : intervalWord Kt (s.fringes (s.S.left k)) ≠ []) (hspot : PassSpot r (e k).val) :
    PassAt Kt K letters decs PM r nm e (s.canon Kt) r₀ ds T.stripMarks.gclean k yf ys := by
  have hu := uinv_canon_of_stateInv inv hsup hp
  have hcf := canon_fringes_pass (Kt := Kt) hfr
  have hb : s.S.left k ∈ s.blacks.flatten := (passNorm_mem_blacks s k _).mp dat.b_mem
  have hk := inv.cname_mark k dat.black
  have hvs := canon_verts_pass (Kt := Kt) dat
  refine ⟨hD, fun f hf => ?_, ?_, hu.leaves_nodup, ?_, ?_, hS, ?_, dat.mem, dat.black, dat.a_ne_b (inv.passNorm k),
    dat.loop, ⟨?_, ?_, dat.nodup, fun n hn => dat.fresh n (List.mem_of_mem_filter hn)⟩, ?_, hspot⟩
  · rw [hcf] at hf
    obtain ⟨-, h₁, h₂, -⟩ := inv.fringe_ok _ f hf
    exact ⟨h₁, h₂⟩
  · rw [hcf]; exact inv.interval_nodup hb
  · have h := hu.records.vertNodup
    have h' := nodup_of_flatMap_cons Prod.fst Prod.snd h
    exact h'.of_map _
  · have hl := dat.leaf_k (inv.passNorm k)
    change s.cname k ∈ T.leaves at hl
    rw [CTree.leaves_gclean]
    exact CTree.mem_leaves_stripMarks_of_ne hk.1 hk.2 hl
  · rw [hvs]; exact List.mem_append_right _ List.mem_cons_self
  · show yf.map s.ltr = intervalWord Kt ((s.canon Kt).fringes (s.S.left k))
    rw [hcf]; exact dat.letters_f
  · show ys.map s.ltr = (intervalWord Kt ((s.canon Kt).fringes (s.S.left k))).map flipLetter
    rw [hcf]; exact dat.letters_s
  · rw [hcf]; exact hw

end SymPlGH.Paper.Section14Record
