module

public import SymPlGH.Paper.Section14RecordMoveWLPBeyondValue
public import SymPlGH.Paper.Section14RecordMoveM2InvExprs

/-!
# The content of the face beyond the leg of `P_z` after the move (Lemma 14.11)

After the move the content of the face beyond the leg of `P_z` is the fourth of the nodes `beyondNodes` written after
the expressions of the record and of the emitted vector. At the index lists of its reading (the legs before the
second sides of the stack, the new names of the interval, the legs of the decoder, the legs after) it is the sum over
the indices `w` of the closed string of the emitted vector at the new legs and `w` times the old content at `w` read
backwards (`wlp_content_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The content after the move.** For a record `r'` extending `r` by the nodes of the emitted vector (the last one
at `E`) and the four nodes `beyondNodes` on the old content `node`, with the rotations and closings at the letter
counts `p` (before the second sides), `a + b` (the new legs) and `a + b + s`, the content at the reading
`xp ++ y ++ nn ++ xs` is the sum over the closed string. -/
theorem wlp_content_value (K : RecordKit) (hK : K.DetachedLocal) {r r' : Record} (lkE : List ENode) (more : WordProgram)
    (U : Option (ℕ × ℕ × Bool)) (node k₁ k₂ k₃ : ℕ) (hlk : lkE ≠ [])
    (hprog : r'.program = r.program ++ more)
    (hexprs : r'.exprs = r.exprs ++ lkE ++ beyondNodes (r.exprs.length + lkE.length) node
      (r.exprs.length + lkE.length - 1) k₁ k₂ k₃ U)
    (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hnode : node < r.exprs.length) (a b u p s : ℕ)
    (hu : match U with | some (_, pU, _) => (r'.program.word pU).length = u | none => u = 0)
    (hk₁ : k₁ = p) (hk₂ : k₂ = a + b) (hk₃ : k₃ = a + b + s)
    (hV : (nodeValue K r node).tgt.length = p + u + s)
    (hE : (nodeValue K r' (r.exprs.length + lkE.length - 1)).tgt.length = a + b + u)
    (xp y nn xs : List ℕ) (hp : xp.length = p) (hy : y.length = a) (hn : nn.length = b) (hs : xs.length = s) :
    contentMap K r' (r.exprs.length + lkE.length + 3) (xp ++ y ++ nn ++ xs) =
      sumOver K.A.dim ((nodeValue K r' (r.exprs.length + lkE.length - 1)).tgt.drop (a + b)) fun w =>
        (nodeValue K r' (r.exprs.length + lkE.length - 1)).f (y ++ nn ++ w) [] *
          contentMap K r node (xp ++ w.reverse ++ xs) := by
  have hext : r.Extends r' := ⟨⟨more, hprog⟩, ⟨lkE ++ beyondNodes (r.exprs.length + lkE.length) node
    (r.exprs.length + lkE.length - 1) k₁ k₂ k₃ U, by rw [hexprs, List.append_assoc]⟩⟩
  have hold : nodeValue K r' node = nodeValue K r node := nodeValue_extend hK hext hB hbelow node hnode
  set pre := r.exprs ++ lkE with hpre
  have hpl : pre.length = r.exprs.length + lkE.length := by simp [hpre]
  have hlkpos : 0 < lkE.length := List.length_pos_of_ne_nil hlk
  have hρ : node < pre.length := by omega
  have hEl : r.exprs.length + lkE.length - 1 < pre.length := by omega
  have hex' : r'.exprs = pre ++ beyondNodes pre.length node (r.exprs.length + lkE.length - 1) k₁ k₂ k₃ U := by
    rw [hexprs, hpl]
  unfold contentMap
  rw [← hold]
  rcases U with _ | ⟨key, pU, inv⟩
  · have hv := beyondNodes_value_none K r' pre node _ k₁ k₂ k₃ hex' hρ hEl
    rw [hpl] at hv
    rw [hv, hk₁, hk₃]
    have hu0 : u = 0 := hu
    subst hu0
    exact beyond_value_none K.A.dim _ _ a b p s (by simpa using hE) (by rw [hold]; simpa using hV) xp y nn xs hp hy hn hs
  · have hv := beyondNodes_value K r' pre node _ k₁ k₂ k₃ key pU inv hex' hρ hEl
    rw [hpl] at hv
    have hu' : (r'.program.word pU).length = u := hu
    rw [hv, hk₁, hk₂, hk₃, hu']
    exact beyond_value K.A.dim _ _ a b u p s hE (by rw [hold]; exact hV) xp y nn xs hp hy hn hs

end SymPlGH.Paper.Section14Record
