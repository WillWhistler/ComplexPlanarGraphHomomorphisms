module

public import PlanarHom.PlanarityLRComponentPortHeights
public import PlanarHom.FinitePermutationCycleWords

/-!
# Full computed contour ranks

The public port word filters out selected-tree darts. The unfiltered contour
word gives a rank to every dart in the component, including the two sides of
each selected-tree edge. Both ranks preserve the same strict contour-key
order. Full ranks can therefore act as common coordinates for tree events
and non-tree boundary ports.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph.Kasteleyn PlanarityLRDirect PlanarityLRRawConstraints
open PlanarityLRConstraints PlanarityLRConstraintBlocks
open FinitePermutationCycles

/-- The entire computed contour cycle from its canonical root-row start. -/
def componentFullWord (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length)) :
    List (Dart (Fin g.edges.length)) :=
  dfsContourWord g hg bits (componentContourStart g hg bits base)

/-- The full word contains exactly the darts in the computed DFS component. -/
theorem mem_componentFullWord
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base p : Dart (Fin g.edges.length)) :
    p ∈ componentFullWord g hg bits base ↔
      componentRoot g (dartHost g base) =
        componentRoot g (dartHost g p) := by
  change p ∈ cycleWord (dfsContour g hg bits)
      (componentContourStart g hg bits base) ↔ _
  rw [mem_cycleWord,
    dfsContour_sameCycle_iff_componentRoot_eq,
    componentStart_componentRoot]

/-- The non-tree port word is exactly the filter of the full contour word. -/
theorem componentPortWord_eq_full_filter
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length)) :
    componentPortWord g hg bits base =
      (componentFullWord g hg bits base).filter
        (fun a => !(isTree g a.1.val)) := rfl

theorem mem_componentFullWord_of_port
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length))
    {p : Dart (Fin g.edges.length)}
    (hp : p ∈ componentPortWord g hg bits base) :
    p ∈ componentFullWord g hg bits base := by
  rw [componentPortWord_eq_full_filter] at hp
  exact (List.mem_filter.mp hp).1

/-- The full contour uses the same strict lexicographic keys. -/
theorem componentFullWord_key_sorted
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length)) :
    (componentFullWord g hg bits base).Pairwise
      (fun a b => contourKey g bits (eraseDart a) <
        contourKey g bits (eraseDart b)) :=
  dfsContourWord_key_sorted g hg bits
    (componentContourStart g hg bits base)
    (componentStart_isRootFirst g hg bits base)

/-- A real-valued rank for every dart in the full component contour. -/
def componentFullHeight (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base p : Dart (Fin g.edges.length)) : ℝ :=
  ((componentFullWord g hg bits base).idxOf p : ℝ)

theorem componentFullHeight_injective
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length)) :
    Function.Injective (fun p : {a : Dart (Fin g.edges.length) //
      a ∈ componentFullWord g hg bits base} =>
      componentFullHeight g hg bits base p.val) := by
  intro p q heq
  apply idxOf_mem_injective (componentFullWord g hg bits base)
  exact Nat.cast_injective heq

theorem componentFullHeight_eq_of_mem
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length))
    {p q : Dart (Fin g.edges.length)}
    (hp : p ∈ componentFullWord g hg bits base)
    (hq : q ∈ componentFullWord g hg bits base)
    (h : componentFullHeight g hg bits base p =
      componentFullHeight g hg bits base q) : p = q := by
  have hsub :
      (⟨p, hp⟩ : {a : Dart (Fin g.edges.length) //
        a ∈ componentFullWord g hg bits base}) = ⟨q, hq⟩ :=
    componentFullHeight_injective g hg bits base h
  exact congrArg (fun a : {a : Dart (Fin g.edges.length) //
    a ∈ componentFullWord g hg bits base} => a.val) hsub

theorem componentFullHeight_onPorts_injective
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length)) :
    Function.Injective (fun p : {a : Dart (Fin g.edges.length) //
      a ∈ componentPortWord g hg bits base} =>
      componentFullHeight g hg bits base p.val) := by
  intro p q heq
  have hp := mem_componentFullWord_of_port g hg bits base p.property
  have hq := mem_componentFullWord_of_port g hg bits base q.property
  have hsub :
      (⟨p.val, hp⟩ : {a : Dart (Fin g.edges.length) //
        a ∈ componentFullWord g hg bits base}) = ⟨q.val, hq⟩ :=
    componentFullHeight_injective g hg bits base heq
  have hval : p.val = q.val :=
    congrArg (fun a : {a : Dart (Fin g.edges.length) //
      a ∈ componentFullWord g hg bits base} => a.val) hsub
  exact Subtype.ext hval

theorem componentFullHeight_strict
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length))
    {p q : Dart (Fin g.edges.length)}
    (hp : p ∈ componentFullWord g hg bits base)
    (hq : q ∈ componentFullWord g hg bits base)
    (hkey : contourKey g bits (eraseDart p) <
      contourKey g bits (eraseDart q)) :
    componentFullHeight g hg bits base p <
      componentFullHeight g hg bits base q :=
  Nat.cast_lt.mpr
    (sorted_key_idxOf_lt _ _
      (componentFullWord_key_sorted g hg bits base) hp hq hkey)

/-- Both height conventions make the same comparison whenever the contour
keys are strictly ordered. -/
theorem componentPortAndFullHeight_strict
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length))
    {p q : Dart (Fin g.edges.length)}
    (hp : p ∈ componentPortWord g hg bits base)
    (hq : q ∈ componentPortWord g hg bits base)
    (hkey : contourKey g bits (eraseDart p) <
      contourKey g bits (eraseDart q)) :
    componentPortHeight g hg bits base p <
        componentPortHeight g hg bits base q ∧
      componentFullHeight g hg bits base p <
        componentFullHeight g hg bits base q :=
  ⟨componentPortHeight_strict g hg bits base hp hq hkey,
    componentFullHeight_strict g hg bits base
      (mem_componentFullWord_of_port g hg bits base hp)
      (mem_componentFullWord_of_port g hg bits base hq) hkey⟩

theorem componentFullHeight_noncrossing
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base a b c d : Dart (Fin g.edges.length))
    (ha : a ∈ componentFullWord g hg bits base)
    (hb : b ∈ componentFullWord g hg bits base)
    (hc : c ∈ componentFullWord g hg bits base)
    (hd : d ∈ componentFullWord g hg bits base)
    (hkey : PortNoncrossing
      (contourKey g bits (eraseDart a))
      (contourKey g bits (eraseDart b))
      (contourKey g bits (eraseDart c))
      (contourKey g bits (eraseDart d))) :
    PortNoncrossing
      (componentFullHeight g hg bits base a)
      (componentFullHeight g hg bits base b)
      (componentFullHeight g hg bits base c)
      (componentFullHeight g hg bits base d) := by
  let S := {p : Dart (Fin g.edges.length) //
    p ∈ componentFullWord g hg bits base}
  exact PortNoncrossing.map_with
    (fun p : S => contourKey g bits (eraseDart p.val))
    (fun p : S => componentFullHeight g hg bits base p.val)
    (fun {p q} h => componentFullHeight_strict g hg bits base
      p.property q.property h)
    (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (c := ⟨c, hc⟩) (d := ⟨d, hd⟩) hkey

/-- The accepted raw LR constraints still give noninterleaving when every
port is placed at its rank in the full contour, including tree darts. -/
theorem componentOccurrenceFullHeights_noninterleaving
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (hLR : LRCondition g (bitSide bits))
    (halign : Aligned (bitSide bits) (alignmentPairs g))
    (base : Dart (Fin g.edges.length)) (e f : Fin g.edges.length)
    (he : typedOutward g e ∈ componentPortWord g hg bits base)
    (hf : typedOutward g f ∈ componentPortWord g hg bits base)
    (hne : e ≠ f) :
    Noninterleaving
      (min (componentFullHeight g hg bits base (typedOutward g e))
        (componentFullHeight g hg bits base
          (reversePerm _ (typedOutward g e))))
      (max (componentFullHeight g hg bits base (typedOutward g e))
        (componentFullHeight g hg bits base
          (reversePerm _ (typedOutward g e))))
      (min (componentFullHeight g hg bits base (typedOutward g f))
        (componentFullHeight g hg bits base
          (reversePerm _ (typedOutward g f))))
      (max (componentFullHeight g hg bits base (typedOutward g f))
        (componentFullHeight g hg bits base
          (reversePerm _ (typedOutward g f)))) := by
  have he' := (mem_componentPortWord g hg bits base _).mp he
  have hf' := (mem_componentPortWord g hg bits base _).mp hf
  simp only [dartHost_typedOutward, typedOutward_index] at he' hf'
  have hkey := nonTree_port_key_noncrossing g hg bits hLR halign
    e.isLt f.isLt he'.2 hf'.2
    (fun h => hne (Fin.ext h)) (he'.1.symm.trans hf'.1)
  have hmemE := componentPortWord_reverse_mem g hg bits base he
  have hmemF := componentPortWord_reverse_mem g hg bits base hf
  have hraw : PortNoncrossing
      (contourKey g bits (eraseDart (typedOutward g e)))
      (contourKey g bits
        (eraseDart (reversePerm _ (typedOutward g e))))
      (contourKey g bits (eraseDart (typedOutward g f)))
      (contourKey g bits
        (eraseDart (reversePerm _ (typedOutward g f)))) := by
    simpa only [erase_typedOutward, erase_reversePerm] using hkey
  exact componentFullHeight_noncrossing g hg bits base _ _ _ _
    (mem_componentFullWord_of_port g hg bits base he)
    (mem_componentFullWord_of_port g hg bits base hmemE)
    (mem_componentFullWord_of_port g hg bits base hf)
    (mem_componentFullWord_of_port g hg bits base hmemF) hraw

end PlanarHom.PlanarityLRRealization
