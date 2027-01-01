module

public import SymPlGH.Problem.Reverse.ReverseFaceComponentOrbits
public import SymPlGH.Problem.Public.PublicForwardPolygonalDrawing
public import SymPlGH.Problem.DrawnComponentLabels
public import SymPlGH.Problem.Reverse.ReverseBlackFaceWhiteAccess

/-!
# The same black face fans on disconnected sources

Place each original connected component in its own region. The finite
disjoint union retains the original sites, chosen roots and corner
numbers, including isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider.ReverseFaceComponent

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization
open SymPlGH.Bridge.RotationContour SymPlGH.Bridge.RotationWheel
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open Function
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype E] {G : MultiGraph V E} [DecidableEq (Dart E)]
    (R : RotationRows G) (black : Dart E → Bool) [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black]
    (stable : ∀ a, black ((R.rotation * reversePerm E) a) = black a)

local notation "C" => Component.Index G
local notation "tail" => displacedBlackVisitTail (R.rotation * reversePerm E) black
local notation "arrive" => reverseBlackFaceArrival (R := R) black stable
local notation "orbitIn" => fun c : C => {o // orbitClass R black o = c}

private abbrev partTail (c : C) (o : orbitIn c) : ℕ := tail o.val

private def partArrival (c : C) (v : ReverseFaceVisit (partTail R black c)) : Component.Vertex G c :=
  ⟨arrive ⟨v.1.val,v.2⟩,by
    let a := (displacedBlackVisitRead (R.rotation * reversePerm E) black stable ⟨v.1.val,v.2⟩).val
    change Component.vertexClass G (G.dartPair (reversePerm E a)).1 = c
    rw [← Component.edgeClass_dartHost]
    exact (visit_edgeClass R black stable ⟨v.1.val,v.2⟩).trans v.1.property⟩

private abbrev partGraph (c : C) :=
  reverseFaceAssemblyGraph (partTail R black c) (partArrival R black stable c)

private def joinOrbits (f : DisplacedBlackOrbit (R.rotation * reversePerm E) black → Type) :
    (Σ c : C, Σ o : orbitIn c, f o.val) ≃ Σ o, f o :=
  (Equiv.sigmaAssoc (fun (c : C) (o : orbitIn c) => f o.val)).symm.trans
    (Equiv.sigmaCongrLeft (Equiv.sigmaFiberEquiv (orbitClass R black)))

private def joinedAssembly :
    IncidenceEquiv (finiteDisjointUnion (partGraph R black stable)) (reverseFaceAssemblyGraph tail arrive) := by
  let visits := joinOrbits R black (fun o => Fin (tail o + 1))
  let cols := joinOrbits R black (fun o => ReverseFanColumn (tail o))
  let sites := Equiv.sigmaFiberEquiv (Component.vertexClass G)
  let l := (Equiv.sigmaSumDistrib ..).trans (sites.sumCongr visits)
  let r := (Equiv.sigmaSumDistrib ..).trans (visits.sumCongr cols)
  let e := (Equiv.sigmaSumDistrib ..).trans
    (((Equiv.sigmaProdDistrib ..).symm.trans (visits.prodCongr (Equiv.refl Bool))).sumCongr
      ((Equiv.sigmaProdDistrib ..).symm.trans (cols.prodCongr (Equiv.refl (Fin 3)))))
  refine ⟨(Equiv.sigmaSumDistrib ..).trans (l.sumCongr r),e,?_,?_⟩
  · rintro ⟨c,⟨a,b⟩ | ⟨⟨o,j⟩,k⟩⟩
    · cases b <;> rfl
    · rfl
  · rintro ⟨c,⟨a,b⟩ | ⟨⟨o,j⟩,k⟩⟩ <;> rfl

private theorem cast_columnCorner {m n : ℕ} (h : m = n) (j : ReverseFanColumn m) (k : Fin 3) :
    (cast (congrArg ReverseFanColumn h) j).corner k = (j.corner k).cast (congrArg (· + 1) h) := by
  subst n
  rfl

private theorem partGraph_planar [Fintype V] (c : Component.Index G)
    (zero : (rotationSystem R).planarEulerMeasure = 0)
    (contrasts : ∀ a, black (reversePerm E a) = !black a) :
    (partGraph R black stable c).Planar := by
  by_cases edgeful : Nonempty (Component.Edge G c)
  · let := edgeful
    let F := Component.rows G R c
    let := localRoots R black c
    let f := localFace R c
    let b := localBlack black c
    let colour := local_stable R black c stable
    let index := localOrbitEquiv R black c
    let width := local_visit_tail R black c
    let D := Component.graph G c
    let inside := reverseBlackFaceArrival (R := F) b colour
    let visits : DisplacedBlackVisit f b ≃ ReverseFaceVisit (partTail R black c) :=
      Equiv.sigmaCongr index (fun o => finCongr (congrArg (· + 1) (width o)))
    let cols : ReverseFaceColumn (displacedBlackVisitTail f b) ≃ ReverseFaceColumn (partTail R black c) :=
      Equiv.sigmaCongr index (fun o => Equiv.cast (congrArg ReverseFanColumn (width o)))
    have read (v : DisplacedBlackVisit f b) : partArrival R black stable c (visits v) = inside v := by
      apply Subtype.ext
      rcases v with ⟨o,i⟩
      change (G.dartPair (reversePerm E (displacedBlackVisitRead (R.rotation * reversePerm E) black stable
        ⟨(index o).val,i.cast (congrArg (· + 1) (width o))⟩).val)).1 =
        (D.dartPair (reversePerm _ (displacedBlackVisitRead f b colour ⟨o,i⟩).val)).1.val
      rw [Component.liftDart_host,← local_visit_read R black c stable o i]
      rfl
    let sides := ((Equiv.refl (Component.Vertex G c)).sumCongr visits).sumCongr (visits.sumCongr cols)
    let arms := (visits.prodCongr (Equiv.refl Bool)).sumCongr (cols.prodCongr (Equiv.refl (Fin 3)))
    let same : IncidenceEquiv (reverseFaceAssemblyGraph (displacedBlackVisitTail f b) inside)
        (partGraph R black stable c) := {
      vertex := sides
      edge := arms
      src_eq := by
        rintro (⟨v,d⟩ | ⟨⟨o,j⟩,k⟩)
        · cases d
          · exact congrArg (Sum.inl ∘ Sum.inl) (read v)
          · rfl
        · change Sum.inl (Sum.inr ⟨index o,(cast (congrArg ReverseFanColumn (width o)) j).corner k⟩) =
            Sum.inl (Sum.inr (visits ⟨o,j.corner k⟩))
          rw [cast_columnCorner (width o)]
          rfl
      dst_eq := by rintro (⟨v,d⟩ | ⟨⟨o,j⟩,k⟩) <;> rfl }
    let a : Dart (Component.Edge G c) := (Classical.choice edgeful,true)
    let white := if b a then reversePerm _ a else a
    have whiteBit : b white = false := by
      cases sign : b a with
      | false => simp only [white,sign,Bool.false_eq_true,ite_false]
      | true =>
        have flip : b (reversePerm _ a) = !b a := contrasts (Component.liftDart G a)
        simp [white,sign,flip]
    obtain ⟨P,M,aligned,forward⟩ := exists_forwardPolygonalDrawing_of_connected_rotation F
      (componentMeasure_zero R c zero) (Component.connected G c)
    have pre := M.drawing.support_isPreconnected_of_connected (D.dartPair white).1 (Component.connected G c)
    obtain ⟨out,_,_,_,_,_,_,_,_,_,_,_⟩ :=
      M.exists_reverseBlackFaceDrawing_withWhiteAccess b colour P aligned forward pre white whiteBit
    exact same.planar_iff.mp ⟨out⟩
  · let _ : IsEmpty (orbitIn c) :=
      ⟨fun o => edgeful ⟨⟨(displacedBlackOrbitRep (R.rotation * reversePerm E) black o.val).1,o.property⟩⟩⟩
    let _ : IsEmpty (ReverseFaceVisit (partTail R black c)) := ⟨fun v => isEmptyElim v.1⟩
    let _ : IsEmpty (ReverseFaceColumn (partTail R black c)) := ⟨fun v => isEmptyElim v.1⟩
    exact MultiGraph.planar_of_isEmpty_edges (partGraph R black stable c)

/-- Planarity of all selected black fans with the literal original
face clock, including the graphs with zero vertices or no edges. -/
theorem assembly_planar [Fintype V]
    (zero : (rotationSystem R).planarEulerMeasure = 0)
    (contrasts : ∀ a, black (reversePerm E a) = !black a) :
    (reverseFaceAssemblyGraph tail arrive).Planar :=
  (joinedAssembly R black stable).planar_iff.mp
    (finiteDisjointUnion_planar (fun _ => inferInstance) (fun _ => inferInstance)
      (partGraph R black stable) (fun c => partGraph_planar R black stable c zero contrasts))

end SymPlGH.ProjectingSpider.ReverseFaceComponent
