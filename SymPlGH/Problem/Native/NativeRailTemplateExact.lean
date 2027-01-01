module

public import SymPlGH.Problem.Native.NativeRailTemplateProgram
public import SymPlGH.Problem.Native.NativeRailPieceAddress

/-!
# Correctness of the native template serializer

The port embedding identifies each physical local vertex exactly.
The supplied finite permutation names its logical socket. Private
vertices have compact ranks within their original shore. The
printed piece is the actual marked template at those addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH
open scoped Classical

/-- Both shores retain their original local vertex numbers. -/
def localSocketNumber {graph : GraphCode} (v : ShoreVertices graph) : TemplateSocket :=
  v.elim (fun i => (false,i.val)) (fun i => (true,i.val))

private theorem localSocketNumber_injective (graph : GraphCode) :
    Function.Injective (localSocketNumber (graph := graph)) := by
  intro a b eq
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (Fin.ext (congrArg Prod.snd eq))
  · exact (Bool.false_ne_true (congrArg Prod.fst eq)).elim
  · exact (Bool.false_ne_true (congrArg Prod.fst eq).symm).elim
  · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd eq))

namespace TemplateAddresses

theorem privateVertices_nodup (request : TemplateAddresses) (right : Bool) (count : ℕ) :
    (request.privateVertices right count).Nodup :=
  List.nodup_range.filter _

/-- Private ranks cover exactly the allocated consecutive interval
on each shore, even when boundary ports interleave private vertices. -/
def privateRank (request : TemplateAddresses) (right : Bool) (count : ℕ) :
    {v : Fin count // (right,v.val) ∉ request.1.1} ≃ Fin (request.privateVertices right count).length := by
  let row := request.privateVertices right count
  have member (v : {v : Fin count // (right,v.val) ∉ request.1.1}) : v.val.val ∈ row :=
    (request.mem_privateVertices right count v.val.val).mpr ⟨v.val.isLt,v.property⟩
  refine Equiv.ofBijective (fun v => ⟨row.idxOf v.val.val,List.idxOf_lt_length_iff.mpr (member v)⟩) ⟨?_,?_⟩
  · intro u v numbers
    apply Subtype.ext
    apply Fin.ext
    exact (List.idxOf_inj (member u)).mp (congrArg Fin.val numbers)
  · intro i
    obtain ⟨valid,privateNumber⟩ := (request.mem_privateVertices right count (row.get i)).mp (List.get_mem row i)
    exact ⟨⟨⟨row.get i,valid⟩,privateNumber⟩,
      Fin.ext (List.get_idxOf (request.privateVertices_nodup right count) i)⟩

/-- The private rank of a private vertex is its position in the request's list of private vertices. -/
@[simp] theorem privateRank_val (request : TemplateAddresses) (right : Bool) (count : ℕ)
    (v : {v : Fin count // (right,v.val) ∉ request.1.1}) :
    (request.privateRank right count v).val = (request.privateVertices right count).idxOf v.val.val := rfl

/-- The private address of a private vertex lies in the range starting at the side's base address
    and of length the number of private vertices. -/
theorem privateAddress_in_range (request : TemplateAddresses) (right : Bool) (count : ℕ)
    (v : {v : Fin count // (right,v.val) ∉ request.1.1}) :
    let base := if right then request.2.2 else request.2.1
    base ≤ request.privateAddress right count v.val.val ∧
      request.privateAddress right count v.val.val < base + (request.privateVertices right count).length := by
  intro base
  have rank := (request.privateRank right count v).isLt
  change base ≤ base + _ ∧ base + _ < base + _
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left rank base⟩

variable {l r n : ℕ} {P : Presentation l r} (piece : FieldedInput P)
variable (ports : Fin n ↪ ShoreVertices piece.graph.val)
variable (toLogical : Fin n ≃ Fin n) (shared : Fin n → TemplateSocket) (starts : ℕ × ℕ)

/-- Encode the actual local port embedding and the declared
physical-to-logical chart by finite rows. -/
def ofPorts : TemplateAddresses :=
  ((List.ofFn (localSocketNumber ∘ ports),
    (List.ofFn (Fin.val ∘ toLogical),List.ofFn shared)),starts)

abbrev NativeRailTemplateExact.request := ofPorts piece ports toLogical shared starts
open NativeRailTemplateExact

private theorem read_of_fn {α : Type} (fallback : α) (f : Fin n → α) (i : Fin n) :
    (List.ofFn f)[i.val]?.getD fallback = f i := by
  rw [List.getElem?_ofFn,dite_eq_left i.isLt]
  rfl

/-- The physical shared addresses of a template request are the shared addresses of its logical
    ports. -/
theorem ofPorts_physicalShared :
    (request piece ports toLogical shared starts).physicalShared = List.ofFn (shared ∘ toLogical) := by
  unfold request ofPorts TemplateAddresses.physicalShared
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact read_of_fn (false,0) shared (toLogical i)

private theorem portIndex (i : Fin n) :
    (request piece ports toLogical shared starts).1.1.idxOf (localSocketNumber (ports i)) = i.val := by
  let name := localSocketNumber ∘ ports
  let row := List.ofFn name
  let atPosition : Fin row.length := ⟨i.val,by simpa only [row,List.length_ofFn] using i.isLt⟩
  have named : row.get atPosition = name i := by
    rw [List.get_ofFn]
    rfl
  change row.idxOf (name i) = i.val
  rw [← named]
  exact List.get_idxOf (List.nodup_ofFn_ofInjective
    ((localSocketNumber_injective piece.graph.val).comp ports.injective)) atPosition

/-- The shared numeric address at the actual old port is
read at its exact physical-to-logical slot. -/
theorem ofPorts_vertexAddress_port (i : Fin n) (right : Bool) (v : ℕ)
    (locates : localSocketNumber (ports i) = (right,v)) (count : ℕ) :
    (request piece ports toLogical shared starts).vertexAddress right count v =
      (shared (toLogical i)).2 := by
  have index := portIndex piece ports toLogical shared starts i
  rw [locates] at index
  unfold vertexAddress
  rw [index]
  have length : (request piece ports toLogical shared starts).1.1.length = n := List.length_ofFn
  rw [length,ite_eq_left i.isLt,ofPorts_physicalShared]
  exact congrArg Prod.snd (read_of_fn (false,0) (shared ∘ toLogical) i)

/-- The literal compact address of a private local vertex. -/
def privateAtLocal (request : TemplateAddresses) (p : ShoreVertices piece.graph.val) : ℕ :=
  p.elim (fun v => request.privateAddress false piece.graph.val.leftVertices v.val)
    (fun v => request.privateAddress true piece.graph.val.rightVertices v.val)

private theorem ofPorts_localAddress_agreement (v : ShoreVertices piece.graph.val) :
    let numeric := localSocketNumber v
    let count := if numeric.1 then piece.graph.val.rightVertices else piece.graph.val.leftVertices
    let request := request piece ports toLogical shared starts
    request.vertexAddress numeric.1 count numeric.2 =
      NativeRailPiece.vertexAddress piece ports (fun i => (shared (toLogical i)).2)
        (fun p => privateAtLocal piece request p.val) v := by
  intro numeric count request
  by_cases exposed : v ∈ Set.range ports
  · obtain ⟨i,rfl⟩ := exposed
    rw [NativeRailPiece.vertexAddress_port]
    exact ofPorts_vertexAddress_port piece ports toLogical shared starts i _ _ rfl count
  · rw [← show (⟨v,exposed⟩ : {p : ShoreVertices piece.graph.val // p ∉ Set.range ports}).val = v from rfl,
      NativeRailPiece.vertexAddress_private]
    have absent : numeric ∉ request.1.1 := by
      intro listed
      obtain ⟨i,read⟩ := List.mem_ofFn.mp listed
      exact exposed ⟨i,localSocketNumber_injective piece.graph.val read⟩
    have missing : ¬ request.1.1.idxOf (numeric.1,numeric.2) < request.1.1.length := by
      rw [Prod.eta,List.idxOf_lt_length_iff]
      exact absent
    unfold vertexAddress
    rw [ite_eq_right missing]
    cases v <;> rfl

end TemplateAddresses

private theorem map_range_eq_ofFn (m : ℕ) (f : ℕ → ℕ) :
    (List.range m).map f = List.ofFn (fun i : Fin m => f i.val) := by
  rw [List.ofFn_eq_map,← List.map_coe_finRange_eq_range,List.map_map]
  rfl

variable {l r n : ℕ} {P : Presentation l r} (piece : FieldedInput P)
variable (ports : Fin n ↪ ShoreVertices piece.graph.val)
variable (toLogical : Fin n ≃ Fin n) (shared : Fin n → TemplateSocket) (starts : ℕ × ℕ)

/-- The paid serializer gives exactly the native template's
addressed rows, in its literal edge and mark order. -/
theorem templateSerializer_ofPorts :
    let request := TemplateAddresses.ofPorts piece ports toLogical shared starts
    (templateSerializer P).run (piece,request) =
      (((request.privateVertices false piece.graph.val.leftVertices).length,
        (request.privateVertices true piece.graph.val.rightVertices).length),
        fromPortAddresses piece ports (fun i => (shared (toLogical i)).2)
          (fun p => TemplateAddresses.privateAtLocal piece request p.val)) := by
  intro request
  rw [templateSerializer_run]
  refine Prod.ext rfl ?_
  unfold fromPortAddresses
  apply congrArg (fun words => ofFielded P (words,piece))
  apply Prod.ext
  · change (List.range piece.graph.val.leftVertices).map _ = List.ofFn _
    rw [map_range_eq_ofFn]
    apply congrArg List.ofFn
    funext i
    exact TemplateAddresses.ofPorts_localAddress_agreement piece ports toLogical shared starts (.inl i)
  · change (List.range piece.graph.val.rightVertices).map _ = List.ofFn _
    rw [map_range_eq_ofFn]
    apply congrArg List.ofFn
    funext i
    exact TemplateAddresses.ofPorts_localAddress_agreement piece ports toLogical shared starts (.inr i)

end SymPlGH.TwoSorted.NativeRailPiece
