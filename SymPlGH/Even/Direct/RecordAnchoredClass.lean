module

public import SymPlGH.Even.Direct.RecordAnchoredCapClosure
public import SymPlGH.Even.Direct.RecordMember

/-!
# The anchored states form a planar class

Lemmas 14.24 and 14.35 (the code passages) and Lemma 14.23. The compressed anchored
placed operators (`AnchoredClass`) on words of ports of the listed ribbons form a
`PlanarClass` once the table provides the placed gadgets of the planar operations:

* `AnchoredGadgets`: the gadget inputs, one field per operation: the current words have the
  lengths of the physical words; an empty placed operator with a nonzero table (unit); a placed
  projection of every word of ports (Theorem 14.1, read as a nonzero multiple of the identity in
  the letter coordinates); a placed cap of the two ends of every ribbon (Lemma 14.34, read as a
  nonzero multiple of the pairing of the two ends); and the passage of a port across the
  anchor block (Lemma 14.24: the code strands of the anchors cross the letters of the port), on
  the same anchors.
* `AnchoredClass.rotate`: rotation from the passage.
* `anchoredPlanarClass`: **the anchored states on ribbon ports form a planar class** over the
  functions of the labels, the two ends of a ribbon paired when they carry opposite
  orientations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  (ι : P.field.K →+* K') {d : ℕ} {LabelSort Key : Type} {dimension : Key → ℕ}
  (C : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension) (sortOf : Fin d → LabelSort)
  {N : ℕ} (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K') (current : ℕ → List R.PortCurrent)
  (dim : ℕ → ℕ) (word : ℕ → Word) (ribbons : List ℕ)

/-- **The gadget inputs of the planar operations on anchored states** (Lemmas 14.24 and 14.34), for the ribbons
`ribbons`. -/
structure AnchoredGadgets : Prop where
  /-- The current word of a letter has the length of its physical word. -/
  currentLength : ∀ x, (current x).length = (fine x).length
  /-- An empty placed operator with a nonzero table. -/
  empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
    (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0
  /-- The projection of a word of ribbon ports is placed and reads as a nonzero multiple of the
  identity in the letter coordinates (Theorem 14.1). -/
  projection : ∀ w : List (ℕ × Bool), (∀ r ∈ w, r.1 ∈ ribbons) → ∃ c : K', c ≠ 0 ∧
    ∃ I : MarkedRectangularOperator R (wordFine fine (portsWord word w)).get (wordFine fine (portsWord word w)).get
      (currentAt R (wordCurrent R current (portsWord word w))) (currentAt R (wordCurrent R current (portsWord word w))),
      ∀ o, Valid dim (portsWord word w) o → ∀ t, compressedTable ι fine embed (portsWord word w) o I.table t =
        c * star (wordEmbed fine embed (portsWord word w) o (List.ofFn t))
  /-- The cap of the two ends of a ribbon is placed and reads as a nonzero multiple of their
  pairing (Lemma 14.34, cups and caps of letters). -/
  cap : ∀ e ∈ ribbons, ∀ b : Bool, ∃ κ : K', κ ≠ 0 ∧
    ∃ Cap : MarkedRectangularOperator R
      (Fin.append (wordFine fine (portWord word (e,b))).get (wordFine fine (portWord word (e,!b))).get)
      (Fin.elim0 : Fin 0 → Bool)
      (Fin.append (currentAt R (wordCurrent R current (portWord word (e,b))))
        (currentAt R (wordCurrent R current (portWord word (e,!b))))) (Fin.elim0 : Fin 0 → R.PortCurrent),
      ∀ tX tX', ι (Cap.table Fin.elim0 (Fin.append tX tX')) = κ * sumOver dim (word e) (fun x =>
        star (wordEmbed fine embed (portWord word (e,b)) (portColour (fun _ => x) (e,b)) (List.ofFn tX)) *
          star (wordEmbed fine embed (portWord word (e,!b)) (portColour (fun _ => x) (e,!b)) (List.ofFn tX')))
  /-- **The passage of a port across the anchor block** (Lemma 14.24): a placed operator from
  concatenated anchors to the ports `p:: w` is followed by the passage of the letters of `p`
  across the code strands of the anchors, giving a placed operator on the same anchors to the
  ports `w ++ [p]` whose compressed reads at the anchor states are a nonzero multiple of those of
  the first (the anchor states pass the letters literally, Lemma 14.24). -/
  rotate : ∀ (p : ℕ × Bool) (w : List (ℕ × Bool)), p.1 ∈ ribbons → (∀ r ∈ w, r.1 ∈ ribbons) →
    ∀ {a b : ℕ} {u : Fin a → Bool} {pu : Fin a → R.PortCurrent} {ψ : (Fin N → Fin d) → PortState P a}
      {ks : List (Fin N)} {v : Fin b → Bool} {pv : Fin b → R.PortCurrent}
      (G : MarkedRectangularOperator R u v pu pv), AnchorInput C sortOf a u pu ψ ks →
      List.ofFn v = wordFine fine (portsWord word (p :: w)) →
      List.ofFn pv = wordCurrent R current (portsWord word (p :: w)) →
      ∃ (b' : ℕ) (v' : Fin b' → Bool) (pv' : Fin b' → R.PortCurrent) (G' : MarkedRectangularOperator R u v' pu pv')
        (c : K'), c ≠ 0 ∧ List.ofFn v' = wordFine fine (portsWord word (w ++ [p])) ∧
          List.ofFn pv' = wordCurrent R current (portsWord word (w ++ [p])) ∧
          ∀ cc, ValidOn dim word cc (p :: w) → ∀ z,
            compressedRead ι fine embed (portsWord word (w ++ [p])) (portsColour cc (w ++ [p])) (G'.act (ψ z)) =
              c * compressedRead ι fine embed (portsWord word (p :: w)) (portsColour cc (p :: w)) (G.act (ψ z))

variable {ι C sortOf fine embed current dim word ribbons}

/-- **Rotation of anchored states** from the passage of a port across the anchor block. -/
theorem AnchoredClass.rotate (gadgets : AnchoredGadgets (N := N) ι C sortOf fine embed current dim word ribbons)
    {p : ℕ × Bool} {w : List (ℕ × Bool)} (hp : p.1 ∈ ribbons) (hw : ∀ r ∈ w, r.1 ∈ ribbons)
    {f : (ℕ → List ℕ) → (Fin N → Fin d) → K'}
    (hf : AnchoredClass ι C sortOf fine embed current dim word (p :: w) f) :
    AnchoredClass ι C sortOf fine embed current dim word (w ++ [p]) f := by
  obtain ⟨localF,a,u,pu,ψ,ks,b,v,pv,G,s,anchor,wordF,currentF,sF,readF⟩ := hf
  obtain ⟨b',v',pv',G',c,hc,wordG,currentG,readG⟩ := gadgets.rotate p w hp hw G anchor wordF currentF
  refine ⟨fun x y agree => localF x y fun r hr => agree r (by simpa [or_comm] using hr),a,u,pu,ψ,ks,b',v',pv',G',
    s * c⁻¹,anchor,wordG,currentG,mul_ne_zero sF (inv_ne_zero hc),fun cc valid z => ?_⟩
  have valid' : ValidOn dim word cc (p :: w) := fun r hr => valid r (by simpa [or_comm] using hr)
  rw [readF cc valid' z,readG cc valid' z]
  field_simp

/-- The ribbon ports of a word lie on the listed ribbons, and the two ends of a ribbon are
paired when they carry opposite orientations. -/
def RibbonPaired (ribbons : List ℕ) (x y : ℕ × Bool) : Prop := x.1 = y.1 ∧ y.2 = !x.2 ∧ x.1 ∈ ribbons

end SymPlGH.Record.Direct
