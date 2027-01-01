module

public import SymPlGH.Paper.Section14RecordMoveWBClearCanonPassMaps
public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesAssembly

/-!
# The record after the pass describes the canonical cleaned state after the pass (proof of Theorem 14.10,
`Clearing`)

`PassAt.canon_next`: let the record `r` describe the canonical cleaned state of a marked state `s` with the
invariant, one face piece and no ghost in the fringes along its black faces, with the data of the pass of the corner
`k` on it (`PassAt`, on the vertex with its tree cleaned). Then the record after the pass describes the canonical
cleaned state after the pass of `k` on `s` (from the normal form for the pass), with the naming after the pass and the
same enumeration of the darts.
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

namespace PassAt

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {s : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}

/-- **The record after the pass describes the canonical cleaned state after the pass.** -/
theorem canon_next (P : PassAt Kt K letters decs PM r nm e (s.canon Kt) r₀ ds T.stripMarks.gclean k yf ys)
    (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs) (inv : StateInv Kt letters decs PM s)
    (hsup : Supply s.ltr) {ds₀ : List Dt} (hp : s.pieces = [.face ds₀]) {pre post : List (VRec Dt)}
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (hbk : s.S.left (s.S.left k) ≠ k) :
    DenotesE Kt K (r.passRec (e k).val) P.nm' P.e'
      (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt) := by
  set j := turnTo (s.S.right (s.S.left k)) ds₀ with hj
  have hp₁ : ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).pieces = [.face (ds₀.drop j ++ ds₀.take j)] := by
    show s.pieces.map (Piece.rotateBy (turnTo (s.S.right (s.S.left k)))) = _
    rw [hp]; rfl
  have inv' := (inv.passNorm k).passNext dat laws
  have hu := uinv_canon_of_stateInv inv hsup hp
  have hu' := uinv_canon_of_stateInv inv' hsup hp₁
  have hps : P.passStrip = (WordNode.dualWord (intervalWord Kt (s.fringes (s.S.left k))),
      intervalLegs (s.fringes (s.S.left k)), ys.reverse) := by
    unfold PassAt.passStrip
    rw [canon_fringes_pass hfr]
    rfl
  refine P.next_denotesE hK hu hbk hu' rfl rfl rfl (pre := pre.map VRec.canonTree) (post := post.map VRec.canonTree)
    (List.Perm.of_eq (canon_verts_pass dat)) ?_ (canon_pass_fringes dat hfr) (canon_pass_seg inv dat hfr) ?_ ?_
  · rw [canon_pass_verts inv dat, hps]
    rfl
  · intro ds₀' hp₀'
    have e₀ : ds₀' = ds₀ := by
      have h : s.pieces = [.face ds₀'] := hp₀'
      rw [hp] at h
      simpa using h.symm
    subst e₀
    obtain ⟨j', hj'⟩ := WRec.rotate_ds_eq s.deco ⟨ds₀', fun _ => 0⟩ j
    change ds₀'.drop j ++ ds₀'.take j = ds₀'.rotate j' at hj'
    refine ⟨j', ?_, ?_, fun ℓ => ?_⟩
    · show ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).pieces = _
      rw [hp₁, hj']
    · have hpc : (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt).pieces = [.face (ds₀'.rotate j')] := by
        show ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).pieces = _
        rw [hp₁, hj']
      rw [OState.outerReading_face hpc]
      exact ⟨_, rfl⟩
    · exact pass_canon_outer inv dat hfr laws hp ℓ
  · refine ⟨_, List.Perm.refl _, ?_⟩
    show List.Forall₂ _ (s.whites.map fun w => (⟨w.ds, ghostCapMap (fun n => Kt.dim (s.ltr n).1) s.strip.ghostList
      (itemLegs (s.strip.deco.reading w.ds)) (itemLegs (s.strip.canonBase.deco.reading w.ds)) w.R⟩ : WRec Dt))
      (((s.whites.map fun w => w.rotate s.deco (turnTo (s.S.right (s.S.left k)) w.ds)).map fun w =>
        (⟨w.ds, insertCup yf.head? yf.length
          (itemLegs (((s.passNorm k).passNext₁ Kt pre post r₀ ds T k yf ys).deco.reading w.ds)) w.R⟩ : WRec Dt)).map
        fun w => (⟨w.ds, ghostCapMap (fun n => Kt.dim (s.ltr n).1)
          ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.ghostList
          (itemLegs (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.deco.reading w.ds))
          (itemLegs (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.canonBase.deco.reading w.ds))
          w.R⟩ : WRec Dt))
    refine forall₂_map_map₃ fun w hw => ⟨WRec.rotate_ds_eq s.deco w _, fun ℓ => ?_⟩
    exact pass_canon_white inv dat hfr laws hw ℓ

end PassAt

end SymPlGH.Paper.Section14Record
