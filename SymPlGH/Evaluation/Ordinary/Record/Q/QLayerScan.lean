module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QWireIds
public import SymPlGH.Evaluation.Ordinary.Record.Q.QLayerTemplate

/-!
# The variables of the ports of the layers of an expression

See Lemma 17.27. One pass over the layers of an expression keeps the variables of the
bits of the current word, strand by strand (`perStrand`: the bits of a letter on its first strand). A layer reads the
variables on the strands of its input from its slot on, gives its output bits fresh variables and replaces its input
strands by its output strands (`layerScan`). For every occurrence
it records the variables at its ports in the order of its output and input bits. The pass over the layers of an
expression records, in the order of the layers, the variables `PExpr.locI` of the port locations of its occurrences
(`layerScan_layers`, `emitE_get`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord.Strand

variable {n : ℕ} (nb : Fin n → ℕ) {A : Type} {inp out : A → List (Fin n)}

variable (s : Fin n → ℕ)

/-- **The variables of the bits of a word, strand by strand**: the variables of a letter on its first strand, none on
its other strands. -/
def perStrand : ∀ u : List (Fin n), (WordBit nb u → ℕ) → List (List ℕ)
  | [], _ => []
  | x :: w, f => ((List.finRange (nb x)).map (fun j => f (Sum.inl j)) :: List.replicate (s x - 1) []) ++
      perStrand w (fun b => f (Sum.inr b))

/-- The per-strand lists have one entry per letter. -/
theorem length_perStrand (hs : ∀ x, 0 < s x) : ∀ (u : List (Fin n)) (f : WordBit nb u → ℕ),
    (perStrand nb s u f).length = strandLen s u
  | [], _ => rfl
  | x :: w, f => by
    have := hs x
    simp only [perStrand, List.length_append, List.length_cons, List.length_replicate, length_perStrand hs w,
      strandLen_cons]
    omega

/-- Flattening the per-strand lists gives the bit list. -/
theorem flatten_perStrand : ∀ (u : List (Fin n)) (f : WordBit nb u → ℕ),
    (perStrand nb s u f).flatten = (wordBitList nb u).map f
  | [], _ => rfl
  | x :: w, f => by
    have hr : (List.replicate (s x - 1) ([] : List ℕ)).flatten = [] := by simp
    simp only [perStrand, List.flatten_append, List.flatten_cons, hr, List.append_nil, flatten_perStrand w,
      wordBitList, List.map_append, List.map_map]
    rfl

/-- The per-strand lists of a concatenation. -/
theorem perStrand_append : ∀ (u u' : List (Fin n)) (f : WordBit nb (u ++ u') → ℕ),
    perStrand nb s (u ++ u') f = perStrand nb s u (fun b => f (wordBitAppend nb u u' (Sum.inl b))) ++
      perStrand nb s u' (fun b => f (wordBitAppend nb u u' (Sum.inr b)))
  | [], _, _ => rfl
  | x :: u, u', f => by
    simp only [List.cons_append, perStrand, perStrand_append u u', List.append_assoc]
    rfl

/-- The per-strand lists depend only on the values. -/
theorem perStrand_congr : ∀ (u : List (Fin n)) (f g : WordBit nb u → ℕ), (∀ b, f b = g b) →
    perStrand nb s u f = perStrand nb s u g
  | [], _, _, _ => rfl
  | x :: w, f, g, h => by
    simp only [perStrand, perStrand_congr w _ _ (fun b => h (Sum.inr b))]
    congr 2
    exact List.map_congr_left fun j _ => h _

/-- **One pass over layers**: the variables recorded at the ports of every layer, the counter and the variables of the
strands of the word after the layers. A layer reads the strands from its slot on. -/
def layerScan : List (ℕ × ℕ × A) → ℕ → List (List ℕ) → List (List ℕ) × (ℕ × List (List ℕ))
  | [], c, st => ([], (c, st))
  | l :: Ls, c, st =>
    let outs := perStrand nb s (out l.2.2) (fun b => c + bitIdx nb (out l.2.2) b)
    let ins := (st.drop l.1).take (strandLen s (inp l.2.2))
    let r := layerScan Ls (c + wordBits nb (out l.2.2))
      (st.take l.1 ++ outs ++ st.drop (l.1 + strandLen s (inp l.2.2)))
    ((outs.flatten ++ ins.flatten) :: r.1, r.2)

/-- Scanning a concatenation of layers scans the parts in order. -/
theorem layerScan_append : ∀ (L₁ L₂ : List (ℕ × ℕ × A)) (c : ℕ) (st : List (List ℕ)),
    layerScan nb s (inp := inp) (out := out) (L₁ ++ L₂) c st =
      ((layerScan nb s (inp := inp) (out := out) L₁ c st).1 ++
        (layerScan nb s (inp := inp) (out := out) L₂ (layerScan nb s (inp := inp) (out := out) L₁ c st).2.1
          (layerScan nb s (inp := inp) (out := out) L₁ c st).2.2).1,
        (layerScan nb s (inp := inp) (out := out) L₂ (layerScan nb s (inp := inp) (out := out) L₁ c st).2.1
          (layerScan nb s (inp := inp) (out := out) L₁ c st).2.2).2)
  | [], _, _, _ => rfl
  | l :: L₁, L₂, c, st => by
    simp only [List.cons_append, layerScan, layerScan_append L₁ L₂, List.cons_append]

/-- Scanning shifted layers. -/
theorem layerScan_shift (p : ℕ) (pre : List (List ℕ)) : ∀ (L : List (ℕ × ℕ × A)) (c : ℕ) (st : List (List ℕ)),
    layerScan nb s (inp := inp) (out := out) (L.map fun l => (pre.length + l.1, p + l.2.1, l.2.2)) c (pre ++ st) =
      ((layerScan nb s (inp := inp) (out := out) L c st).1,
        ((layerScan nb s (inp := inp) (out := out) L c st).2.1,
          pre ++ (layerScan nb s (inp := inp) (out := out) L c st).2.2))
  | [], _, _ => rfl
  | l :: L, c, st => by
    have h1 : (pre ++ st).drop (pre.length + l.1) = st.drop l.1 := by
      rw [← List.drop_drop, List.drop_left]
    have h2 : (pre ++ st).take (pre.length + l.1) = pre ++ st.take l.1 := by
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    have h3 : (pre ++ st).drop (pre.length + l.1 + strandLen s (inp l.2.2)) =
        st.drop (l.1 + strandLen s (inp l.2.2)) := by
      rw [Nat.add_assoc, ← List.drop_drop, List.drop_left]
    simp only [List.map_cons, layerScan, h1, h2, h3, List.append_assoc]
    rw [layerScan_shift p pre L]

/-- **The variables at the ports of the occurrences of an expression**, in the order of the layers. -/
def emitE : ∀ {u v : List (Fin n)}, PExpr A inp out u v → ℕ → (WordBit nb u → ℕ) → List (List ℕ)
  | _, _, .atom a, c, ι => [(wordBitList nb (out a)).map (fun b => c + bitIdx nb (out a) b) ++
      (wordBitList nb (inp a)).map ι]
  | _, _, .id _, _, _ => []
  | _, _, .comp f g, c, ι => emitE f c ι ++ emitE g (c + PExpr.nOut nb f) (PExpr.outI nb f c ι)
  | _, _, .tensor (u := u) (u' := u') f g, c, ι => emitE f c (fun b => ι (wordBitAppend nb u u' (Sum.inl b))) ++
      emitE g (c + PExpr.nOut nb f) (fun b => ι (wordBitAppend nb u u' (Sum.inr b)))

/-- The emitted port variables have one entry per occurrence. -/
theorem length_emitE : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (c : ℕ) (ι : WordBit nb u → ℕ),
    (emitE nb e c ι).length = PExpr.occCount e
  | _, _, .atom _, _, _ => rfl
  | _, _, .id _, _, _ => rfl
  | _, _, .comp f g, c, ι => by simp [emitE, PExpr.occCount, length_emitE f, length_emitE g]
  | _, _, .tensor f g, c, ι => by simp [emitE, PExpr.occCount, length_emitE f, length_emitE g]

/-- **The recorded variables of an occurrence are the variables of its port locations.** -/
theorem emitE_get : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (c : ℕ) (ι : WordBit nb u → ℕ) (k : POcc e),
    (emitE nb e c ι)[(PExpr.occEquiv e k : ℕ)]'(by rw [length_emitE]; exact (PExpr.occEquiv e k).isLt) =
      (portLocs nb e k).map (PExpr.locI nb e c ι)
  | _, _, .atom a, c, ι, k => by
    simp only [emitE, portLocs, List.map_append, List.map_map]
    rfl
  | _, _, .id _, _, _, k => (k : Empty).elim
  | _, _, .comp f g, c, ι, k => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · have hk : ((PExpr.occEquiv (.comp f g) (Sum.inl k) : Fin _) : ℕ) = PExpr.occEquiv f k := rfl
      simp only [emitE, hk]
      rw [List.getElem_append_left (by rw [length_emitE]; exact (PExpr.occEquiv f k).isLt), emitE_get f c ι k]
      show _ = List.map _ (List.map _ (portLocs nb f k))
      rw [List.map_map]
      exact List.map_congr_left fun l _ => (locI_compL nb f g c ι l).symm
    · have hk : ((PExpr.occEquiv (.comp f g) (Sum.inr k) : Fin _) : ℕ) =
          PExpr.occCount f + PExpr.occEquiv g k := rfl
      simp only [emitE, hk]
      rw [List.getElem_append_right (by rw [length_emitE]; omega)]
      simp only [length_emitE, Nat.add_sub_cancel_left]
      rw [emitE_get g _ _ k]
      show _ = List.map _ (List.map _ (portLocs nb g k))
      rw [List.map_map]
      exact List.map_congr_left fun l _ => (locI_compR nb f g c ι l).symm
  | _, _, .tensor f g, c, ι, k => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · have hk : ((PExpr.occEquiv (.tensor f g) (Sum.inl k) : Fin _) : ℕ) = PExpr.occEquiv f k := rfl
      simp only [emitE, hk]
      rw [List.getElem_append_left (by rw [length_emitE]; exact (PExpr.occEquiv f k).isLt), emitE_get f _ _ k]
      show _ = List.map _ (List.map _ (portLocs nb f k))
      rw [List.map_map]
      exact List.map_congr_left fun l _ => (locI_tensL nb f g c ι l).symm
    · have hk : ((PExpr.occEquiv (.tensor f g) (Sum.inr k) : Fin _) : ℕ) =
          PExpr.occCount f + PExpr.occEquiv g k := rfl
      simp only [emitE, hk]
      rw [List.getElem_append_right (by rw [length_emitE]; omega)]
      simp only [length_emitE, Nat.add_sub_cancel_left]
      rw [emitE_get g _ _ k]
      show _ = List.map _ (List.map _ (portLocs nb g k))
      rw [List.map_map]
      exact List.map_congr_left fun l _ => (locI_tensR nb f g c ι l).symm

/-- **The pass over the layers of an expression** records the variables of the port locations of its occurrences and
leaves the variables of its output bits in place of those of its input bits. -/
theorem layerScan_layers (hs : ∀ x, 0 < s x) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (c : ℕ)
    (ι : WordBit nb u → ℕ) (rest : List (List ℕ)),
    layerScan nb s (inp := inp) (out := out) (PExpr.layers s e) c (perStrand nb s u ι ++ rest) =
      (emitE nb e c ι, (c + PExpr.nOut nb e, perStrand nb s v (PExpr.outI nb e c ι) ++ rest))
  | _, _, .atom a, c, ι, rest => by
    have hl : (perStrand nb s (inp a) ι).length = strandLen s (inp a) := length_perStrand nb s hs _ _
    simp only [PExpr.layers, layerScan, List.drop_zero, List.take_zero, List.nil_append, PExpr.nOut, emitE,
      PExpr.outI, flatten_perStrand, Nat.zero_add]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
      flatten_perStrand]
  | _, _, .id _, c, ι, rest => by simp [PExpr.layers, layerScan, emitE, PExpr.nOut, PExpr.outI]
  | _, _, .comp f g, c, ι, rest => by
    rw [PExpr.layers, layerScan_append, layerScan_layers hs f c ι rest]
    simp only
    rw [layerScan_layers hs g _ _ rest]
    simp only [emitE, PExpr.nOut, PExpr.outI, Nat.add_assoc]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, c, ι, rest => by
    rw [PExpr.layers, layerScan_append, perStrand_append, List.append_assoc, layerScan_layers hs f c _ _]
    simp only
    rw [← length_perStrand nb s hs v (PExpr.outI nb f c fun b => ι (wordBitAppend nb u u' (Sum.inl b))),
      layerScan_shift nb s, layerScan_layers hs g _ _ rest]
    simp only [emitE, PExpr.nOut, Nat.add_assoc, List.append_assoc, perStrand_append]
    have hL : ∀ b, PExpr.outI nb (f.tensor g) c ι (wordBitAppend nb v v' (Sum.inl b)) =
        PExpr.outI nb f c (fun b => ι (wordBitAppend nb u u' (Sum.inl b))) b := fun b => by
      show Sum.elim _ _ (wordBitSplit nb v v' (wordBitAppend nb v v' (Sum.inl b))) = _
      rw [wordBitSplit_append]
      rfl
    have hR : ∀ b, PExpr.outI nb (f.tensor g) c ι (wordBitAppend nb v v' (Sum.inr b)) =
        PExpr.outI nb g (c + PExpr.nOut nb f) (fun b => ι (wordBitAppend nb u u' (Sum.inr b))) b := fun b => by
      show Sum.elim _ _ (wordBitSplit nb v v' (wordBitAppend nb v v' (Sum.inr b))) = _
      rw [wordBitSplit_append]
      rfl
    rw [perStrand_congr nb s v _ _ hL, perStrand_congr nb s v' _ _ hR]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
