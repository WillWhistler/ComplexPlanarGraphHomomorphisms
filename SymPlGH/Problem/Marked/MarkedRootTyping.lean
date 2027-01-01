module

public import SymPlGH.Problem.Marked.MarkedComponentBridge

/-!
# Typed roots through the same marked bridge writer

The intermediate mark lists are left in the order emitted by the
attachment. The shared stable partition restores the official
ordinary-mark prefix and intrinsic domain tail at the oracle boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingAmbient

open SymPlGH.TwoSorted SymPlGH.MixedRootedClass
open PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open PlanarHom.PrescribedDomains PlanarHom.TypedGadgetAppend
open scoped Classical

variable {b u : ℕ} {B : Fin b → Fin 2 → Fin 2 → Prop} {T : Fin u → Fin 2 → Prop}

/-- The domain at the exact exposed root of a placed mixed code. -/
structure HasMarkedRoot (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (shore : Fin 2) (p : ℕ × MixedCode) : Prop where
  rootLt : p.1 < p.2.vertices
  plane : p.2.underlying.PlanarValid
  tagged : ∃ tag, MarkedTagged B T p.2 tag ∧ tag p.1 = shore

/-- A code with a marked root is planar and valid. -/
theorem HasMarkedRoot.planarValid {shore : Fin 2} {p : ℕ × MixedCode} (read : HasMarkedRoot B T shore p) :
    p.2.PlanarValid b (u + 2) :=
  ⟨read.tagged.choose_spec.1.valid, read.plane⟩

def prependTag (shore : Fin 2) (tag : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  if n = 0 then shore else tag (n - 1)

@[simp] theorem prependTag_zero (shore : Fin 2) (tag : ℕ → Fin 2) :
    prependTag shore tag 0 = shore := by simp [prependTag]

@[simp] theorem prependTag_add (shore : Fin 2) (tag : ℕ → Fin 2) (n : ℕ) :
    prependTag shore tag (1 + n) = tag n := by
  have pos : 1 + n ≠ 0 := by omega
  rw [prependTag, ite_eq_right pos, show 1 + n - 1 = n by omega]

private theorem MarkedProbe.template_marked (probe : MarkedProbe b (u + 2)) (bridge : Fin b)
    {left right : Fin 2} {tag : ℕ → Fin 2} (typed : MarkedTagged B T probe.code tag)
    (atRoot : tag probe.root.val = right) (bridgeAllowed : B bridge left right) :
    MarkedTemplateTyping B T (probe.template bridge) (prependTag left tag) := by
  refine ⟨probe.template_valid bridge, ?_, ?_, ?_⟩
  · change ((probe.code.unaries.map (fun e => (1 + e.1, e.2))).filter
        (fun row => !(decide (row.2 < u)))) =
      (List.range probe.code.vertices).map (fun j => (1 + j, u + (prependTag left tag (1 + j)).val))
    rw [List.filter_map]
    change (probe.code.unaries.filter (fun row => !(decide (row.2 < u)))).map
        (fun e => (1 + e.1, e.2)) = _
    have reserved : (probe.code.unaries.filter (fun row => !(decide (row.2 < u)))) =
        domains u probe.code.vertices tag := typed.reserved
    rw [reserved]
    simp [domains, Function.comp_def]
  · intro e member
    simp only [MarkedProbe.template, probeTemplate, List.mem_cons, List.mem_map] at member
    rcases member with rfl | ⟨old, inProbe, rfl⟩
    · simpa only [prependTag_zero, prependTag_add, atRoot] using bridgeAllowed
    · simpa only [prependTag_add] using typed.edges old inProbe
  · intro row member below
    change row ∈ probe.code.unaries.map _ at member
    obtain ⟨old,inProbe,rfl⟩ := List.mem_map.mp member
    refine ⟨by change 1 ≤ 1 + old.1; omega, ?_⟩
    simpa only [prependTag_add] using typed.marks old inProbe below

/-- The actual bridge preserves the old exposed root, old marks and complete
two-shore language. The only new edge condition is its ordered cross type. -/
theorem HasMarkedRoot.attach {shore other : Fin 2} {p : ℕ × MixedCode}
    (host : HasMarkedRoot B T shore p) (probe : MarkedProbe b (u + 2))
    (probeRoot : HasMarkedRoot B T other (probe.root.val, probe.code))
    (bridge : Fin b) (allowed : B bridge shore other) :
    HasMarkedRoot B T shore (p.1, attachMarkedProbe probe bridge p) := by
  obtain ⟨tagHost, typedHost, rootHost⟩ := host.tagged
  obtain ⟨tagProbe, typedProbe, rootProbe⟩ := probeRoot.tagged
  let fresh := prependTag shore tagProbe
  let out := attachTags p.2 (probe.template bridge) tagHost fresh
  have boundary (v : ℕ) (less : v < (probe.template bridge).boundary) : tagHost ([p.1].getD v 0) = fresh v := by
    have v0 : v = 0 := by change v < 1 at less; omega
    subst v
    simpa [fresh] using rootHost
  have placed : MarkedTagged B T (attachMarkedProbe probe bridge p) out :=
    typedHost.attach (probe.template_marked bridge typedProbe rootProbe allowed) [p.1] rfl
      (by simpa using host.rootLt) boundary
  have same : out p.1 = shore :=
    (attachTags_old _ _ _ _ _ host.rootLt).trans rootHost
  exact ⟨host.rootLt.trans_le (Nat.le_add_right _ _),
    (attachMarkedProbe_planarValid probe bridge p.2 host.planarValid ⟨p.1,host.rootLt⟩).2,
    out, placed, same⟩

/-- A code with a marked root is encoded. -/
theorem HasMarkedRoot.encoded {shore : Fin 2} {p : ℕ × MixedCode} (read : HasMarkedRoot B T shore p) :
    EncodedGraph B T (normalizeMarkedBody u p.2) :=
  read.tagged.choose_spec.1.encoded read.plane

end SymPlGH.IsingAmbient
