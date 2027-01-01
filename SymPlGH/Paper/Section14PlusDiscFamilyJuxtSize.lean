module

public import SymPlGH.Paper.Section14PlusDiscFamilyPeak
public import SymPlGH.Paper.Section14PlusDiscFamilyAssembled

/-! Token count, port cost and maximum token size for juxtaposition and tensor product. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The port is included in the first token at weight four. -/
private theorem juxt_port_le_peak (d : SDisc P) :
    4 * swBits.size d.port ≤ peakTokens (Disc.stoks Cat ws d) := by
  cases d with
  | «local» p lam b =>
    cases lam <;> simp only [Disc.port, Disc.stoks, peakTokens_cons, zeroLen_tag_size,
      listBitEncoding_size_cons', lsize_nil] <;> omega
  | _ =>
    simp only [Disc.port, Disc.stoks, peakTokens_cons, zeroLen_tag_size,
      listBitEncoding_size_cons', lsize_nil, swBits, peakTokens_nil]
    omega

private theorem juxt_disc_raw (x y : SDisc P) :
    let z : SDisc P := .local (x.port ++ (y.port ++ [])) none (.disc x (.disc y .nil))
    (Disc.stoks Cat ws z).length ≤ 128 + (Disc.stoks Cat ws x).length + (Disc.stoks Cat ws y).length ∧
    peakTokens (Disc.stoks Cat ws z) ≤
      128 + peakTokens (Disc.stoks Cat ws x) + peakTokens (Disc.stoks Cat ws y) := by
  have hx := juxt_port_le_peak Cat ws x
  have hy := juxt_port_le_peak Cat ws y
  have hp : swBits.size (x.port ++ y.port) ≤ swBits.size x.port + swBits.size y.port :=
    lsize_append_le sitemBits _ _
  have hn := peakTags
  dsimp only
  simp only [List.append_nil, Disc.stoks, Body.stoks, List.length_cons, List.length_append, List.length_nil,
    peakTokens_cons, peakTokens_append, peakTokens_nil, zeroLen_tag_size, optionBitEncoding_size_none,
    listBitEncoding_size_cons', lsize_nil]
  omega

private theorem juxt_body_raw : ∀ (x y : SBody P),
    (Body.stoks Cat ws (x.append y)).length ≤ (Body.stoks Cat ws x).length + (Body.stoks Cat ws y).length ∧
    peakTokens (Body.stoks Cat ws (x.append y)) ≤
      max (peakTokens (Body.stoks Cat ws x)) (peakTokens (Body.stoks Cat ws y))
  | .nil, y => by
    rw [Body.append]
    exact ⟨Nat.le_add_left _ _, le_max_right _ _⟩
  | .disc d r, y => by
    have ih := juxt_body_raw r y
    simp only [Body.append, Body.stoks, List.length_cons, List.length_append, peakTokens_cons, peakTokens_append]
    omega
  | .leg w r, y => by
    have ih := juxt_body_raw r y
    simp only [Body.append, Body.stoks, List.length_cons, peakTokens_cons]
    omega

private theorem juxt_disc_bounds (senv : ℕ → SNodeParts P) (a b : ℕ) :
    let toks := fun v : Option (SDisc P) => v.map (Disc.stoks Cat ws)
    let x := toks (senv a).disc
    let y := toks (senv b).disc
    let z := toks (sJuxtDisc senv a b)
    tokCount z ≤ 128 + tokCount x + tokCount y ∧ payMax z ≤ 128 + payMax x + payMax y := by
  dsimp only [sJuxtDisc]
  cases (senv a).disc with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some x =>
    cases (senv b).disc with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some y => exact juxt_disc_raw Cat ws x y

private theorem juxt_body_bounds (senv : ℕ → SNodeParts P) (a b : ℕ) :
    let toks := fun v : Option (SBody P) => v.map (Body.stoks Cat ws)
    let x := toks (senv a).body
    let y := toks (senv b).body
    let z := toks (sJuxtBody senv a b)
    tokCount z ≤ tokCount x + tokCount y ∧ payMax z ≤ max (payMax x) (payMax y) := by
  dsimp only [sJuxtBody]
  cases (senv a).body with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some x =>
    cases (senv b).body with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some y => exact juxt_body_raw Cat ws x y

private theorem juxt_tensor_bounds (senv : ℕ → SNodeParts P) (a b : ℕ) :
    let toks := fun v : Option (STerm P) => v.map (Term.stoks (P := P))
    let x := toks (senv a).port
    let y := toks (senv b).port
    let z := toks (sTensorParts senv a b).port
    tokCount z ≤ 1 + tokCount x + tokCount y ∧
    paySum z ≤ 128 + paySum x + paySum y ∧ payMax z ≤ paySum z := by
  dsimp only [sTensorParts]
  cases (senv a).port with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | some x =>
    cases (senv b).port with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | some y =>
      have hn := peakTags
      refine ⟨?_, ?_, peakTokens_le_sum _⟩
      · simp only [tokCount, Option.bind_some, Option.map_some, Option.getD_some, Term.stoks,
          List.length_cons, List.length_append]
        omega
      · simp only [paySum, Option.bind_some, Option.map_some, Option.getD_some, Term.stoks,
          List.map_cons, List.map_append, List.sum_cons, List.sum_append, zeroLen_tag_size,
          optionBitEncoding_size_none, lsize_nil]
        omega

variable (K : RecordKit)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (own : SDiscCtx → ℕ → ENode → ℕ) (a b : ℕ)

/-- The new disc root and body markers fit the juxtaposition allowance. -/
theorem sJuxtStepP_countSpec
    (ho : ∀ (c : SDiscCtx) (i : ℕ), c.Sound Cat → 128 ≤ own c i (.juxt a b)) :
    StepCountSpec Cat legOf (sNodeParts Cat K) own (.juxt a b) := by
  intro c senv i hc
  have h := ho c i hc
  have hd := juxt_disc_bounds Cat c.1.program senv a b
  have hb := juxt_body_bounds Cat c.1.program senv a b
  dsimp only at hd hb
  have hz : tokCount (P := P) none = 0 := rfl
  have hz' : payMax (P := P) none = 0 := rfl
  have hz'' : paySum (P := P) none = 0 := rfl
  simp only [sNodeParts, sJuxtParts, ENode.refs, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, partsCount, partsPay, partsPort, Option.map_none, hz, hz', hz'']
  omega

/-- A tensor also introduces a port term with one extra token. -/
theorem sMTensorStepP_countSpec
    (ho : ∀ (c : SDiscCtx) (i : ℕ), c.Sound Cat → 128 ≤ own c i (.mtensor a b)) :
    StepCountSpec Cat legOf (sNodeParts Cat K) own (.mtensor a b) := by
  intro c senv i hc
  have h := ho c i hc
  have hd := juxt_disc_bounds Cat c.1.program senv a b
  have hb := juxt_body_bounds Cat c.1.program senv a b
  dsimp only at hd hb
  have ht := juxt_tensor_bounds senv a b
  dsimp only [sTensorParts] at ht
  simp only [sNodeParts, sTensorParts, ENode.refs, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, partsCount, partsPay, partsPort]
  omega


end SymPlGH.Paper.Section14Record
