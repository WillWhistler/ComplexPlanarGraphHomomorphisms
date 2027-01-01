module

public import SymPlGH.Paper.Section14CompositeNodes

@[expose] public section

attribute [local simp] Function.swap

/-!
# The disc of the map of a rotated form with readers at the seams (Section 14.10, Lemma 14.43; Lemma 14.36)

The disc of the map of a rotated form (`rotDisc`) wraps the colour wires of its sides by the ports `q₀, …, q_{n-1}` of
`Y^∨`, the first port outermost; after the crossings of `q₀, …, q_{m-1}` the colour wires of a side that is a map `β`
carry the dual of the current `M_m`, the current `M` of the wire of the target of the side transported past the
ports `q_m, …, q_{n-1}` (`PlusCatalogue.trF`). Here, at every seam `m = 1, …, n - 1` between the wraps by `q_{m-1}` and
`q_m`, for each side that is a map `β` (the left side first), the adjoint of the inclusion of a wire `c` spelled
`(M_m, true)` and the inclusion of `c` again are inserted, each a local tensor in its port (C1), the reader at the
source of the inclusion reading `(M_m, true)`. The inclusions and their adjoints at the two ends stay as they are.

* `seamWire`, `seamAt`, `seamSide`, `seamsOf`: the wire, the inclusion and its adjoint at a seam, and the seams;
* `seamAdjR`, `seamInclR`, `seamDisc`: the local tensors of a seam;
* `rotWraps'`, `rotDisc'`, `rotMapDisc'`: the wraps with the seams and the disc of the node;
* `nodePartsWith`, `partsFromWith`: the parts of the nodes with a given disc at the maps of rotated forms
  (`nodePartsWith_rotMapDisc`: with `rotMapDisc` they are `nodeParts`);
* `partsFrom'`, `Record.discAt'`: the family of discs with the seams.
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## The seams -/

/-- **A wire of a seam** of the side `s` at the current `M`: a letter spelled as the dual current `(M, true)` with an
inclusion into the colour wires of the side and its adjoint. -/
def SeamWire (s : Bool) (M : ℕ) (c : Letter) : Prop :=
  Cat.wl c = [(M, true)] ∧ (Cat.inclusion s c).isSome ∧ (Cat.inclusionAdj s c).isSome

instance (s : Bool) (M : ℕ) (c : Letter) : Decidable (SeamWire Cat s M c) := by
  unfold SeamWire; infer_instance

/-- **The wire of a seam** of the side `s` at the current `M`: the first of the candidate letters `cands s` that is a
wire of a seam, where there is one. -/
def seamWire (cands : Bool → List Letter) (s : Bool) (M : ℕ) : Option Letter :=
  (cands s).find? fun c => decide (SeamWire Cat s M c)

/-- **The wire found is a wire of a seam.** -/
theorem seamWire_spec {cands : Bool → List Letter} {s : Bool} {M : ℕ} {c : Letter}
    (h : seamWire Cat cands s M = some c) : SeamWire Cat s M c ∧ c ∈ cands s := by
  unfold seamWire at h
  exact ⟨of_decide_eq_true (List.find?_some (p := fun c => decide (SeamWire Cat s M c)) h),
    List.mem_of_find?_eq_some h⟩

/-- **A wire is found where a candidate is a wire of a seam.** -/
theorem seamWire_isSome_of {cands : Bool → List Letter} {s : Bool} {M : ℕ} (h : ∃ c ∈ cands s, SeamWire Cat s M c) :
    (seamWire Cat cands s M).isSome := by
  obtain ⟨c, hc, hs⟩ := h
  unfold seamWire
  rw [List.find?_isSome]
  exact ⟨c, hc, decide_eq_true hs⟩

/-- The current of the wire of the target of a side: `M` for the wire spelled `(M, true)`. -/
def sideCur (sp : RotSide P) : ℕ := (sp.adj.tgt.headD (0, false)).1

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The inclusion and its adjoint at a seam** of the side `s` at the current `M` at the node `i`: a wire `c` spelled
`(M, true)` among the candidates, its inclusion into the colour wires of the side and the adjoint, the local tensors of the catalogue at the
counters `ji` and `ja` of the node (those of the inclusion and of the adjoint of the side), so that the reader at the
source of the inclusion reads `(M, true)`. -/
noncomputable def seamAt (i ji ja : ℕ) (s : Bool) (M : ℕ) : Option (RotSide P) :=
  (seamWire Cat cands s M).bind fun c =>
    (Cat.occAt ws leg i ja (Cat.inclusionAdj s c) (colourPair Cat s) (Cat.wl c)).bind fun a =>
      (Cat.occAt ws leg i ji (Cat.inclusion s c) (Cat.wl c) (colourPair Cat s)).map fun e =>
        ⟨s, ⟨.local, e, Cat.wl c, colourPair Cat s⟩, ⟨.local, a, colourPair Cat s, Cat.wl c⟩⟩

/-- **The seam `m` of one side** past the ports `D`, with the counters `ji`, `ja` of the side: nothing for an identity;
for a map `β` the inclusion and its adjoint at the current `M_m`, the current of the wire of its target transported
past the ports `D` from the `m`-th. -/
noncomputable def seamSide (i ji ja m : ℕ) (D : List (ℕ × Bool)) : Option (RotSide P) → Option (Option (RotSide P))
  | none => some none
  | some sp => (seamAt Cat ws leg cands i ji ja sp.side (Cat.trF ws (D.drop m) (sideCur sp))).map some

/-- **The seams `m, m + 1, …, m + k - 1`** of the two sides (the right side first in each pair; the right side has the
counters `0`, `3`, the left side `1`, `2`, as in `rotMapDisc`). -/
noncomputable def seamsOf (i : ℕ) (oR oL : Option (RotSide P)) (D : List (ℕ × Bool)) :
    ℕ → ℕ → Option (List (Option (RotSide P) × Option (RotSide P)))
  | _, 0 => some []
  | m, k + 1 => (seamSide Cat ws leg cands i 0 3 m D oR).bind fun sR =>
      (seamSide Cat ws leg cands i 1 2 m D oL).bind fun sL =>
      (seamsOf i oR oL D (m + 1) k).map fun ss => (sR, sL) :: ss

/-- The adjoint of the inclusion at a seam of the right side, the colour wires of the left side beside it. -/
def seamAdjR (oL sR : Option (RotSide P)) (Δ : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  match sR with
  | none => Δ
  | some sp => .local (colourPair Cat sp.side ++ rotSideColours Cat oL)
      (some (.tensor (.atom sp.adj) (.ident (rotSideColours Cat oL)))) (.disc Δ .nil)

/-- The inclusion at a seam of the right side, the colour wires of the left side beside it. -/
def seamInclR (oL sR : Option (RotSide P)) (Δ : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  match sR with
  | none => Δ
  | some sp => .local (sp.incl.src ++ rotSideColours Cat oL)
      (some (.tensor (.atom sp.incl) (.ident (rotSideColours Cat oL)))) (.disc Δ .nil)

/-- **A seam**: at the left side the adjoint of the inclusion and the inclusion (`adjL`, `inclL`), the colour wires of
the right side before them; then at the right side the adjoint and the inclusion, the colour wires of the left side
beside them. -/
def seamDisc (oR oL : Option (RotSide P)) (ss : Option (RotSide P) × Option (RotSide P))
    (Δ : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  adjL Cat oR ss.2 (inclL Cat oR ss.2 (seamAdjR Cat oL ss.1 (seamInclR Cat oL ss.1 Δ)))

/-- The wrap by the port `q` round a disc whose port is the colour wires of the two sides. -/
def rotWrap (oR oL : Option (RotSide P)) (q : ℕ × Bool) (Δ : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  .wrap (rotSideColours Cat oR ++ rotSideColours Cat oL) (Cat.pws ws [q]) (rotChi Cat ws oR oL q) Δ

/-- **The wraps by a list of ports with the seams between them**, the first port outermost, the seams taken in their
order. -/
def rotWraps' (oR oL : Option (RotSide P)) :
    List (Option (RotSide P) × Option (RotSide P)) → List (ℕ × Bool) → Disc Letter (Piece P) → Disc Letter (Piece P)
  | _, [], Δ => Δ
  | _, [q], Δ => rotWrap Cat ws oR oL q Δ
  | ss, q :: q' :: rest, Δ =>
      rotWrap Cat ws oR oL q (seamDisc Cat oR oL (ss.headD (none, none)) (rotWraps' oR oL ss.tail (q' :: rest) Δ))

/-- **The disc of the map of a rotated form with the seams**: `rotDisc` with the seams `ss` between its wraps. -/
def rotDisc' (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P))) (c₁ c₂ : List Item)
    (dJ : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  .pairing (inclR oR oL (inclL Cat oR oL (rotWraps' Cat ws oR oL ss (rotPorts Cat ws c₁)
      (adjL Cat oR oL (adjR Cat oR oL dJ)))))
    [] (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) (Cat.pws ws (Cat.ports ws c₂) ++ Cat.pws ws (Cat.ports ws c₁))
    ⟨.pairing, Cat.capPorts ws (leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁))),
      WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) ++ Cat.pws ws (Cat.ports ws c₁), []⟩

open Classical in
/-- **The disc of the map of a rotated form with the seams** `.rotMap tR tL j k`: as `rotMapDisc`, with the seams
`1, …, n - 1` between the wraps by the `n` ports, where each seam has its local tensors. -/
noncomputable def rotMapDisc' (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (dJ : Option (Disc Letter (Piece P))) (i tR tL j k : ℕ) : Option (Disc Letter (Piece P)) :=
  match dJ, legs tR, legs tL, legs j with
  | some dJ, some lR, some lL, some lJ =>
      match splitItems ws k lJ.2, splitItems ws ((itemsWord ws lR.1).length - k) lR.1,
          splitItems ws ((itemsWord ws lL.1).length - k) lL.1, splitItems ws k lL.2, splitItems ws k lR.2 with
      | some cJ, some cR, some cL, some cLt, some cRt =>
          if cJ.1.all (itemIsNode ws) then
            match rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
                (itemsWord ws cR.1) (itemsWord ws cRt.2),
                rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
                (itemsWord ws cL.1) (itemsWord ws cLt.2) with
            | some oR, some oL =>
                (seamsOf Cat ws leg cands i oR oL (rotPorts Cat ws cJ.1) 1 ((rotPorts Cat ws cJ.1).length - 1)).map
                  fun ss => rotDisc' Cat ws oR oL ss cJ.1 cJ.2 dJ
            | _, _ => none
          else none
      | _, _, _, _, _ => none
  | _, _, _, _ => none

/-! ## The family with a given disc at the maps of rotated forms -/

/-- **The parts of one node of the expressions** with the rule `rmd` for the disc of a map of a rotated form (from the
disc of the map of the form, the node and the arguments of `.rotMap`); every other node as `nodeParts`. -/
noncomputable def nodePartsWith (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (env : ℕ → NodeParts P) (i : ℕ) (e : ENode) : NodeParts P :=
  match e with
  | .rotMap tR tL j k =>
      match rmd (env j).disc i tR tL j k with
      | some Δ => discParts Δ
      | none => ⟨none, none, none⟩
  | e => nodeParts Cat ws leg K legs G env i e

/-- **With `rotMapDisc` the parts are those of `nodeParts`.** -/
theorem nodePartsWith_rotMapDisc (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (env : ℕ → NodeParts P) (i : ℕ) (e : ENode) :
    nodePartsWith Cat ws leg K legs G (rotMapDisc Cat ws leg K legs) env i e = nodeParts Cat ws leg K legs G env i e := by
  cases e <;> rfl

/-- **Away from the maps of rotated forms the parts do not depend on the rule.** -/
theorem nodePartsWith_of_ne (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (env : ℕ → NodeParts P) (i : ℕ) (e : ENode) (he : ∀ tR tL j k, e ≠ .rotMap tR tL j k) :
    nodePartsWith Cat ws leg K legs G rmd env i e = nodeParts Cat ws leg K legs G env i e := by
  cases e with
  | rotMap tR tL j k => exact absurd rfl (he tR tL j k)
  | _ => rfl

/-- **The parts at a map of a rotated form.** -/
theorem nodePartsWith_rotMap (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (env : ℕ → NodeParts P) (i tR tL j k : ℕ) :
    nodePartsWith Cat ws leg K legs G rmd env i (.rotMap tR tL j k) =
      match rmd (env j).disc i tR tL j k with
      | some Δ => discParts Δ
      | none => ⟨none, none, none⟩ := rfl

/-- The parts of all nodes of an expression list with the rule `rmd`, written after those of an earlier prefix. -/
noncomputable def partsFromWith (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P))) :
    ℕ → List (NodeParts P) → List ENode → List (NodeParts P)
  | _, acc, [] => acc
  | i, acc, e :: rest =>
      partsFromWith K legs G rmd (i + 1)
        (acc ++ [nodePartsWith Cat ws leg K legs G rmd (fun j => acc.getD j ⟨none, none, none⟩) i e]) rest

/-- **With `rotMapDisc` the family is `partsFrom`.** -/
theorem partsFromWith_rotMapDisc (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) :
    ∀ (i : ℕ) (acc : List (NodeParts P)) (es : List ENode),
      partsFromWith Cat ws leg K legs G (rotMapDisc Cat ws leg K legs) i acc es = partsFrom Cat ws leg K legs G i acc es
  | _, _, [] => rfl
  | i, acc, e :: rest => by
      rw [partsFromWith, partsFrom, nodePartsWith_rotMapDisc]
      exact partsFromWith_rotMapDisc K legs G (i + 1) _ rest

/-- The parts of all nodes with the seams at the maps of rotated forms. -/
noncomputable abbrev partsFrom' (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) :
    ℕ → List (NodeParts P) → List ENode → List (NodeParts P) :=
  partsFromWith Cat ws leg K legs G (rotMapDisc' Cat ws leg cands K legs)

/-- **The disc of the node `i`** of the expressions of a record, with the seams at the maps of rotated forms. -/
noncomputable def Record.discAt' (K : RecordKit) (r : Record) (i : ℕ) : Option (Disc Letter (Piece P)) :=
  ((partsFrom' Cat r.program leg cands K (r.exprLegs K) (Record.gapPlan Cat K r) 0 [] r.exprs).getD i ⟨none, none, none⟩).disc

end SymPlGH.Paper.Section14Composite
