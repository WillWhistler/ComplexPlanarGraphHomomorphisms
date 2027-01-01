module

public import SymPlGH.Paper.Section14PlusDetachedReaderTree
public import SymPlGH.Paper.Section14PlusDiscLeavesKeyed

/-!
# The readers of the expansion of a detached tree at its disc, with their keys (Section 14.10, Lemma 14.47)

The expansion of a detached tree on the wire `m` is `incl ; (1 ⊗ (one ; φ) ⊗ 1) ; (1 ⊗ χ_Y) ; (two ⊗ 1_Y)`, its
disc the last local tensor `topPiece` (with `incl`, `one`, `two`) followed by the disc of the tree. The readers lie on
the legs of `incl`, `one`, `two` and of the local tensors of the tree; each goes to the reader of the same letter of the
copy of its local tensor in the disc (`detNodeImg`). The keys of the expansion are those of `incl`, `one`, the tree and
`two`, the keys of the disc those of `incl`, `one`, `two` and the tree; the key of the variable of a reader in the
expansion is the key of the variable of its image in the written-out disc (`detNode_readers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

section Lists

variable {α : Type} (A B C E : List α)

theorem getElem?_app4_a {k : ℕ} (h : k < A.length) : (A ++ B ++ C ++ E)[k]? = A[k]? := by
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_left h]

theorem getElem?_app4_b {k : ℕ} (h : k < B.length) : (A ++ B ++ C ++ E)[A.length + k]? = B[k]? := by
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left h]

theorem getElem?_app4_c {k : ℕ} (_h : k < C.length) :
    (A ++ B ++ C ++ E)[A.length + B.length + k]? = C[k]? := by
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
  congr 1; omega

theorem getElem?_app4_d {k : ℕ} (h : k < E.length) :
    (A ++ B ++ C ++ E)[A.length + B.length + C.length + k]? = E[k]? := by
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
  congr 1; omega

theorem getElem?_app4_swap_c {iT iD r : ℕ} (hT : iT = A.length + B.length + r)
    (hD : iD = A.length + B.length + E.length + r) (hr : r < C.length) :
    (A ++ B ++ C ++ E)[iT]? = (A ++ B ++ E ++ C)[iD]? := by
  subst hT hD
  rw [getElem?_app4_c A B C E hr, getElem?_app4_d A B E C hr]

theorem getElem?_app4_swap_d {iT iD r : ℕ} (hT : iT = A.length + B.length + C.length + r)
    (hD : iD = A.length + B.length + r) (hr : r < E.length) :
    (A ++ B ++ C ++ E)[iT]? = (A ++ B ++ E ++ C)[iD]? := by
  subst hT hD
  rw [getElem?_app4_d A B C E hr, getElem?_app4_c A B E C hr]

theorem getElem?_app4_swap_ab {iT iD : ℕ} (hTD : iT = iD) (hr : iT < A.length + B.length) :
    (A ++ B ++ C ++ E)[iT]? = (A ++ B ++ E ++ C)[iD]? := by
  subst hTD
  have h1 : A ++ B ++ C ++ E = (A ++ B) ++ (C ++ E) := by simp
  have h2 : A ++ B ++ E ++ C = (A ++ B) ++ (E ++ C) := by simp
  have h3 : iT < (A ++ B).length := by simpa using hr
  rw [h1, h2, List.getElem?_append_left h3, List.getElem?_append_left h3]

end Lists

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (lg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ)

local notation "𝐊" => plusKinds Cat ws
local notation "𝐯" => pieceVars (P := P)

/-! ## The numbers of keys -/

theorem length_legKeysAt (j : ℕ) : ∀ (off : ℕ) (w : Word),
    (legKeysAt lg i j off w).length = plusVarCount (Cat.readsAt ws (lg i j) off w)
  | _, [] => rfl
  | off, a :: rest => by
      simp only [legKeysAt, List.length_append, List.length_map, List.length_range, PlusCatalogue.readsAt,
        length_legKeysAt j (off + 1) rest, plusVarCount]

theorem length_occKeys (j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) :
    (occKeys lg i j u v).length = nVars (Cat.wrapOcc ws (lg i j) k u v) := by
  simp only [occKeys, List.length_append, length_legKeysAt Cat ws lg i, List.length_singleton]
  rw [nVars_eq_varCount]
  simp only [PlusCatalogue.wrapOcc, plusVarCount]
  omega

theorem occAt_length_occKeys {j : ℕ} {ko : Option (Fin P.R.signature.coupons)} {u v : Word} {e : CExpr P.R.signature}
    (h : Cat.occAt ws lg i j ko u v = some e) : (occKeys lg i j u v).length = nVars e := by
  unfold PlusCatalogue.occAt at h
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact length_occKeys Cat ws lg i j k u v

variable (s : Bool)

theorem readoutMap_length_keys (k : ℕ) : ∀ (d p j : ℕ) (e : CExpr P.R.signature),
    Cat.readoutMap ws lg i s k d p j = some e →
      (occKeys lg i j [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))).length = nVars e
  | 0, p, j, e, h => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt] at h
      exact occAt_length_occKeys Cat ws lg i h
  | d + 1, p, j, e, h => by
      cases hsp : readoutSplit ws p with
      | none => simp [PlusCatalogue.readoutMap, hsp] at h
      | some xz =>
          obtain ⟨xa, z⟩ := xz
          rw [readoutMap_succ Cat ws lg i s k d p j hsp] at h
          obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [nVars_crossNodeC_eq]
          exact readoutMap_length_keys k d z j inner hinner

mutual
/-- **The keys of a subtree are as many as the variables of its expansion.** -/
theorem treeMap_length_keys : ∀ (t : RTree) (j : ℕ) (tm : CExpr P.R.signature) (jt : ℕ),
    Cat.treeMap ws lg i s t j = some (tm, jt) → (treeKeys Cat lg i s t j).1.length = nVars tm
  | .equality cs, j, tm, jt, h => by
      rw [PlusCatalogue.treeMap] at h; rw [treeKeys]; exact forestMap_length_keys cs j tm jt h
  | .crossing _ p inv c, j, tm, jt, h => by
      rw [treeMap_crossing] at h
      obtain ⟨⟨cm, cjt⟩, hcj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [treeKeys, nVars_crossNodeC_eq]
      exact treeMap_length_keys c j cm cjt hcj
  | .readout _ k p d, j, tm, jt, h => by
      rw [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he0, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [treeKeys]
      exact readoutMap_length_keys Cat ws lg i s k d p j e he0
  | .corner _, j, tm, jt, h => by rw [PlusCatalogue.treeMap] at h; cases h

theorem forestMap_length_keys : ∀ (cs : RForest) (j : ℕ) (tm : CExpr P.R.signature) (jt : ℕ),
    Cat.forestMap ws lg i s cs j = some (tm, jt) → (forestKeys Cat lg i s cs j).1.length = nVars tm
  | .nil, j, tm, jt, h => by rw [PlusCatalogue.forestMap] at h; cases h
  | .cons t .nil, j, tm, jt, h => by
      rw [PlusCatalogue.forestMap] at h; rw [forestKeys]; exact treeMap_length_keys t j tm jt h
  | .cons t (.cons t' rest), j, tm, jt, h => by
      simp only [PlusCatalogue.forestMap] at h
      obtain ⟨dup, hdup, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨tmt, jtt⟩, htj, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨tmr, jtr⟩, hrj, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs : (treeKeys Cat lg i s t (j + 1)).2 = jtt := by
        rw [treeKeys_snd Cat lg i s t (j + 1)]
        exact (treeMap_snd_eq_localWords Cat ws lg i s t (j + 1) tmt jtt htj).symm
      rw [forestKeys] <;> try (intro hh; cases hh)
      simp only [List.length_append, occAt_length_occKeys Cat ws lg i hdup, hs,
        treeMap_length_keys t (j + 1) tmt jtt htj, forestMap_length_keys (.cons t' rest) jtt tmr jtr hrj]
      simp only [nVars, CExpr.varKinds, List.length_append, List.length_singleton]
      omega
end

section Shift

variable {n : ℕ} {S : CouponSignature n}

/-- **A reader of a part at a place is a reader of the whole**, at any first leaf and first variable. -/
theorem varLetters_posAt_mem {c d : CExpr S} {od id vbd : ℕ} (h : PosAt c d od id vbd) {vb0 o0 : ℕ} {y : ℕ × ℕ}
    {u : ℕ} (hy : (y, u) ∈ varLetters d vb0 o0) (vb' o' : ℕ) :
    ((o' + (od + (y.1 - o0)), y.2), vb' + (vbd + (u - vb0))) ∈ varLetters c vb' o' := by
  have h1 := varLetters_shift_mem hy vbd od
  have h2 := varLetters_posAt h _ h1
  have h3 := varLetters_shift_mem h2 vb' o'
  simpa using h3

end Shift

section Node

variable (hleaf : ∀ j o a, leafCount (lg i j o a) = 1)

include hleaf in
theorem leafCount_wrapOcc' (j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) :
    leafCount (Cat.wrapOcc ws (lg i j) k u v) = u.length + v.length + 3 := by
  simp only [PlusCatalogue.wrapOcc, leafCount, leafCount_readsAt Cat ws lg i hleaf]
  omega

set_option maxHeartbeats 2000000 in
include hleaf in
/-- **The readers of the expansion of a detached tree at its disc, with their keys**: every reader of the expansion
goes to a reader of the same letter of a copy of its local tensor in the disc, and the key of its variable in the
expansion is the key of the variable of the copy in the written-out disc. -/
theorem detNode_readers (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature))
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) (envK : ℕ → List PlusVarKey)
    (legs' : ℕ → Option (List Item × List Item)) (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (penv : ℕ → NodeParts P) (envK' : ℕ → KeyParts)
    {t : RTree} {w : ℕ} {m : Letter} {l : List Item} {G : List ℕ} {xT : CExpr P.R.signature}
    {Δ : Disc Letter (Piece P)} (hsrc : (K.detached t ws w).src = [m]) (hl : t.items = some l)
    (hT : Cat.nodePlus ws lg K legs env i (.detached t w) = some xT)
    (hD : detachedDisc Cat ws lg i m t G = some Δ) :
    ∀ vb o x v, (x, v) ∈ varLetters xT vb o → ∃ p dl a mA,
      detNodeImg Cat ws lg i m t G (Cat.ports ws (dualItems l)) o x = some (p, dl, x.2) ∧
      (Δ.term 𝐊).sub p = some (.atom a) ∧ (∀ vb' o', ((o' + dl, x.2), vb' + mA) ∈ varLetters a.expr vb' o') ∧
      vb ≤ v ∧ v - vb < (nodeTextKeys Cat ws lg K rotT envK i (.detached t w)).length ∧
      Term.wpre 𝐯 (Δ.term 𝐊) p + mA < (nodeDiscKeys Cat ws lg K legs' rotD penv envK' i (.detached t w)).disc.length ∧
      (nodeTextKeys Cat ws lg K rotT envK i (.detached t w))[v - vb]? =
        (nodeDiscKeys Cat ws lg K legs' rotD penv envK' i (.detached t w)).disc[Term.wpre 𝐯 (Δ.term 𝐊) p + mA]? := by
  intro vb o x v hx
  simp only [PlusCatalogue.nodePlus, hsrc] at hT
  obtain ⟨incl, hincl, hT⟩ := Option.bind_eq_some_iff.mp hT
  obtain ⟨one, hone, hT⟩ := Option.bind_eq_some_iff.mp hT
  obtain ⟨⟨tmE, tjt⟩, htm, hT⟩ := Option.bind_eq_some_iff.mp hT
  obtain ⟨two, htwo, hT⟩ := Option.bind_eq_some_iff.mp hT
  rw [hl] at hT
  simp only [Option.map_some, Option.some.injEq] at hT
  subst hT
  simp only [detachedDisc, hincl, hone, Option.bind_some] at hD
  obtain ⟨⟨dt, djt⟩, hdt, hD⟩ := Option.bind_eq_some_iff.mp hD
  obtain ⟨two', htwo', hD⟩ := Option.map_eq_some_iff.mp hD
  subst hD
  obtain ⟨hj, hn, hr⟩ := detTree_readers Cat ws lg i (Cat.side m) hleaf t 2 G tmE tjt dt djt htm hdt
  subst hj
  rw [htwo, Option.some.injEq] at htwo'
  subst htwo'
  have kI := occAt_length_occKeys Cat ws lg i hincl
  have kO := occAt_length_occKeys Cat ws lg i hone
  have kW := occAt_length_occKeys Cat ws lg i htwo
  have kT := treeMap_length_keys Cat ws lg i (Cat.side m) t 2 tmE djt htm
  have hsnd : (treeKeys Cat lg i (Cat.side m) t 2).2 = djt := by
    rw [treeKeys_snd Cat lg i (Cat.side m) t 2]
    exact (treeMap_snd_eq_localWords Cat ws lg i (Cat.side m) t 2 tmE djt htm).symm
  simp only [nodeTextKeys, nodeDiscKeys, hsrc, detTopKeys, KeyParts.ofDisc, hsnd]
  simp only [varLetters, List.mem_append, varLetters_eq_nil_noVars _ (cexprNoVars_crossLeft Cat ws _ false _),
    varLetters_eq_nil_noVars _ (cexprNoVars_idPorts Cat ws _), List.not_mem_nil, false_or, or_false] at hx
  have nTen : ∀ a b : CExpr P.R.signature, nVars (a.tensor b) = nVars a + nVars b := fun a b => by
    simp [nVars, CExpr.varKinds]
  have nCmp : ∀ a b : CExpr P.R.signature, nVars (a.comp b) = nVars a + nVars b := fun a b => by
    simp [nVars, CExpr.varKinds]
  have nId : ∀ q, nVars (CExpr.identity (S := P.R.signature) q) = 0 := fun _ => rfl
  have nCup : ∀ q, nVars (CExpr.cup (S := P.R.signature) q) = 0 := fun _ => rfl
  have nCl := nVars_crossLeft Cat ws (Cat.side m) false (Cat.ports ws (dualItems l))
  have lOcc : ∀ {j : ℕ} {ko : Option (Fin P.R.signature.coupons)} {u v' : Word} {e : CExpr P.R.signature},
      Cat.occAt ws lg i j ko u v' = some e → leafCount e = u.length + v'.length + 3 := by
    intro j ko u v' e h
    unfold PlusCatalogue.occAt at h
    obtain ⟨k, -, hk⟩ := Option.map_eq_some_iff.mp h
    rw [← hk, leafCount_wrapOcc' Cat ws lg i hleaf]
  have lI := lOcc hincl
  have lO := lOcc hone
  have lW := lOcc htwo
  simp only [List.length_cons, List.length_nil] at lI lO lW
  simp only [nTen, nCmp, nId, nCl, leafCount, Nat.add_zero] at hx
  simp only [List.length_append]
  have wD : Term.wsum 𝐯 (dt.term 𝐊) = nVars tmE := by rw [← nVars_flatten, hn]
  have wTP : 𝐯 (topPiece Cat ws (Cat.side m) (Cat.wl m) incl one two) = nVars incl + nVars one + nVars two := by
    simp only [pieceVars, topPiece, nTen, nCmp, nId, nCup]
    omega
  rcases hx with hx | (hx | hx) | hx
  · -- a reader of the inclusion
    obtain ⟨h1, h2, h3⟩ := varLetters_bounds_gen _ _ _ x v hx
    have h4 := (SymPlGH.Paper.Decorations.varLetters_snd_range _ _ _ x v hx).2
    refine ⟨[Step.compL], x.1 - o, topPiece Cat ws (Cat.side m) (Cat.wl m) incl one two, v - vb, ?_, ?_, ?_,
      h3, ?_, ?_, ?_⟩
    · simp only [detNodeImg]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp [Disc.term, Term.sub]
    · intro vb' o'
      simp only [topPiece, varLetters, List.mem_append]
      exact Or.inl (varLetters_shift_mem hx vb' o')
    · simp only [nVars] at *; omega
    · simp only [Disc.term, Term.wpre]; simp only [nVars] at *; omega
    · simp only [Disc.term, Term.wpre, Nat.zero_add]
      simp only [nVars] at *
      exact getElem?_app4_swap_ab _ _ _ _ rfl (by omega)
  · -- a reader of the equality tensor of one leg
    obtain ⟨h1, h2, h3⟩ := varLetters_bounds_gen _ _ _ x v hx
    have h4 := (SymPlGH.Paper.Decorations.varLetters_snd_range _ _ _ x v hx).2
    have hp : PosAt (topPiece Cat ws (Cat.side m) (Cat.wl m) incl one two).expr one _ _ _ :=
      PosAt.tens_l (PosAt.tens_r (PosAt.compL (PosAt.compR PosAt.refl)))
    refine ⟨[Step.compL], x.1 - o, topPiece Cat ws (Cat.side m) (Cat.wl m) incl one two, v - vb, ?_, ?_, ?_,
      by omega, ?_, ?_, ?_⟩
    · simp only [detNodeImg]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp [Disc.term, Term.sub]
    · intro vb' o'
      have := varLetters_posAt_mem hp hx vb' o'
      simp only [leafCount, nId, Nat.zero_add, Nat.add_zero] at this
      convert this using 3 <;> omega
    · simp only [nVars] at *; omega
    · simp only [Disc.term, Term.wpre]; simp only [nVars] at *; omega
    · simp only [Disc.term, Term.wpre, Nat.zero_add]
      simp only [nVars] at *
      exact getElem?_app4_swap_ab _ _ _ _ rfl (by omega)
  · -- a reader of the tree
    obtain ⟨h1, h2, h3⟩ := varLetters_bounds_gen _ _ _ x v hx
    obtain ⟨q, dl, a, mA, hq, hs, hv, hw⟩ := hr _ [Step.compR, Step.tens_l] _ x v hx
    refine ⟨[Step.compR, Step.tens_l] ++ q, dl, a, mA, ?_, ?_, hv, by omega, ?_, ?_, ?_⟩
    · unfold detNodeImg
      dsimp only
      rw [htm]
      simp only [Option.map_some, Option.getD_some]
      split_ifs <;> first | (exfalso; omega) | skip
      rw [← hq]
      congr 1
      omega
    · simpa [Disc.term, Body.term, Term.sub] using hs
    · have h4 := (SymPlGH.Paper.Decorations.varLetters_snd_range _ _ _ x v hx).2
      simp only [nVars] at *; omega
    · simp only [Disc.term, Body.term, List.cons_append, List.nil_append, Term.wpre, Term.wsum, wTP]
      have h4 := (SymPlGH.Paper.Decorations.varLetters_snd_range _ _ _ x v hx).2
      simp only [nVars] at *; omega
    · simp only [Disc.term, Body.term, List.cons_append, List.nil_append, Term.wpre, Term.wsum, wTP]
      have h4 := (SymPlGH.Paper.Decorations.varLetters_snd_range _ _ _ x v hx).2
      simp only [nVars] at *
      exact getElem?_app4_swap_c _ _ _ _ (r := v - vb - (incl.varKinds.length + one.varKinds.length))
        (by omega) (by omega) (by omega)
  · -- a reader of the equality tensor of two legs
    obtain ⟨h1, h2, h3⟩ := varLetters_bounds_gen _ _ _ x v hx
    have h4 := (SymPlGH.Paper.Decorations.varLetters_snd_range _ _ _ x v hx).2
    have hp : PosAt (topPiece Cat ws (Cat.side m) (Cat.wl m) incl one two).expr two _ _ _ :=
      PosAt.tens_l (PosAt.compR (PosAt.tens_l (PosAt.compR (PosAt.compR PosAt.refl))))
    refine ⟨[Step.compL], (Cat.wl m).length + 13 + (x.1 - (o + leafCount incl + (1 + (leafCount one +
      leafCount tmE + 1)) + (1 + leafCount (Cat.crossLeft ws (Cat.side m) false (Cat.ports ws (dualItems l)))))),
      topPiece Cat ws (Cat.side m) (Cat.wl m) incl one two, nVars incl + nVars one + (v - (vb + nVars incl +
        (nVars one + nVars tmE))), ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
    · unfold detNodeImg
      dsimp only
      rw [htm]
      simp only [Option.map_some, Option.getD_some]
      split_ifs <;> first | (exfalso; omega) | skip
      simp only [Option.some.injEq, Prod.mk.injEq, and_true, true_and]
      omega
    · simp [Disc.term, Term.sub]
    · intro vb' o'
      have := varLetters_posAt_mem hp hx vb' o'
      simp only [leafCount, nId, nCup, nTen, nCmp, Nat.zero_add, Nat.add_zero] at this
      convert this using 3 <;> omega
    · simp only [nVars] at *; omega
    · simp only [Disc.term, Term.wpre]; simp only [nVars] at *; omega
    · simp only [Disc.term, Term.wpre, Nat.zero_add]
      simp only [nVars] at *
      exact getElem?_app4_swap_d _ _ _ _
        (r := v - (vb + (incl.varKinds.length + (one.varKinds.length + tmE.varKinds.length))))
        (by omega) (by omega) (by omega)

end Node

/-! ## Only the legs of the node count -/

section Congr

variable {lg₁ lg₂ : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} (hl : lg₁ i = lg₂ i)
include hl

theorem occAt_legs_congr (j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    Cat.occAt ws lg₁ i j k u v = Cat.occAt ws lg₂ i j k u v := by
  simp [PlusCatalogue.occAt, hl]

theorem readoutMap_congr (k : ℕ) : ∀ (d p j : ℕ),
    Cat.readoutMap ws lg₁ i s k d p j = Cat.readoutMap ws lg₂ i s k d p j
  | 0, p, j => by simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, occAt_legs_congr Cat ws i hl]
  | d + 1, p, j => by simp only [PlusCatalogue.readoutMap, readoutMap_congr k d]

mutual
theorem treeMap_congr : ∀ (t : RTree) (j : ℕ), Cat.treeMap ws lg₁ i s t j = Cat.treeMap ws lg₂ i s t j
  | .equality cs, j => by simp only [PlusCatalogue.treeMap, forestMap_congr cs j]
  | .crossing _ p inv c, j => by simp only [PlusCatalogue.treeMap, treeMap_congr c j]
  | .readout _ k p d, j => by simp only [PlusCatalogue.treeMap, readoutMap_congr Cat ws i s hl k d p j]
  | .corner _, j => by simp only [PlusCatalogue.treeMap]

theorem forestMap_congr : ∀ (cs : RForest) (j : ℕ), Cat.forestMap ws lg₁ i s cs j = Cat.forestMap ws lg₂ i s cs j
  | .nil, j => by simp only [PlusCatalogue.forestMap]
  | .cons t .nil, j => by simp only [PlusCatalogue.forestMap, treeMap_congr t j]
  | .cons t (.cons t' rest), j => by
      simp only [PlusCatalogue.forestMap, occAt_legs_congr Cat ws i hl, treeMap_congr t (j + 1),
        forestMap_congr (.cons t' rest)]
end

theorem detReadImg_congr (k : ℕ) : ∀ (d p j o : ℕ) (G : List ℕ) (pre : List Step),
    detReadImg Cat ws lg₁ i s k d p j o G pre = detReadImg Cat ws lg₂ i s k d p j o G pre
  | 0, p, j, o, G, pre => by funext x; simp only [detReadImg, readoutMap_congr Cat ws i s hl]
  | d + 1, p, j, o, G, pre => by
      funext x; simp only [detReadImg, readoutMap_congr Cat ws i s hl, detReadImg_congr k d]

mutual
theorem detTreeImg_congr : ∀ (t : RTree) (j o : ℕ) (G : List ℕ) (pre : List Step),
    detTreeImg Cat ws lg₁ i s t j o G pre = detTreeImg Cat ws lg₂ i s t j o G pre
  | .equality cs, j, o, G, pre => by funext x; simp only [detTreeImg, detForestImg_congr cs]
  | .crossing _ p inv c, j, o, G, pre => by
      funext x; simp only [detTreeImg, treeMap_congr Cat ws i s hl, detTreeImg_congr c]
  | .readout _ k p d, j, o, G, pre => by funext x; simp only [detTreeImg, detReadImg_congr Cat ws i s hl]
  | .corner _, j, o, G, pre => by funext x; simp only [detTreeImg]

theorem detForestImg_congr : ∀ (cs : RForest) (j o : ℕ) (G : List ℕ) (pre : List Step),
    detForestImg Cat ws lg₁ i s cs j o G pre = detForestImg Cat ws lg₂ i s cs j o G pre
  | .nil, j, o, G, pre => by funext x; simp only [detForestImg]
  | .cons t .nil, j, o, G, pre => by funext x; simp only [detForestImg, detTreeImg_congr t]
  | .cons t (.cons t' rest), j, o, G, pre => by
      funext x
      simp only [detForestImg, treeMap_congr Cat ws i s hl, forestMap_congr Cat ws i s hl,
        detForestImg_congr (.cons t' rest), detTreeImg_congr t]
end

omit hl in
include hl in
theorem detNodeImg_congr (m : Letter) (t : RTree) (G : List ℕ) (Y : List (ℕ × Bool)) (o : ℕ) (x : ℕ × ℕ) :
    detNodeImg Cat ws lg₁ i m t G Y o x = detNodeImg Cat ws lg₂ i m t G Y o x := by
  have hf : ∀ s o' G', detFrontImg Cat ws lg₁ i s t o' G' = detFrontImg Cat ws lg₂ i s t o' G' := by
    intro s o' G'; funext g
    simp only [detFrontImg, treeMap_congr Cat ws i _ hl, detTreeImg_congr Cat ws i _ hl]
  simp only [detNodeImg, hf, treeMap_congr Cat ws i _ hl, detTreeImg_congr Cat ws i _ hl]

omit hl in
include hl in
theorem nodePlus_detached_congr (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature)) (t : RTree) (w : ℕ) :
    Cat.nodePlus ws lg₁ K legs env i (.detached t w) = Cat.nodePlus ws lg₂ K legs env i (.detached t w) := by
  simp only [PlusCatalogue.nodePlus, occAt_legs_congr Cat ws i hl, treeMap_congr Cat ws i _ hl]

theorem legKeysAt_legs_congr (j : ℕ) : ∀ (off : ℕ) (w : Word), legKeysAt lg₁ i j off w = legKeysAt lg₂ i j off w
  | _, [] => rfl
  | off, a :: rest => by simp only [legKeysAt, hl, legKeysAt_legs_congr j (off + 1) rest]

theorem occKeys_legs_congr (j : ℕ) (u v : Word) : occKeys lg₁ i j u v = occKeys lg₂ i j u v := by
  simp only [occKeys, legKeysAt_legs_congr i hl]

mutual
theorem treeKeys_legs_congr : ∀ (t : RTree) (j : ℕ), treeKeys Cat lg₁ i s t j = treeKeys Cat lg₂ i s t j
  | .equality cs, j => by simp only [treeKeys, forestKeys_legs_congr cs j]
  | .crossing _ _ _ c, j => by simp only [treeKeys, treeKeys_legs_congr c j]
  | .readout _ k _ d, j => by simp only [treeKeys, occKeys_legs_congr i hl]
  | .corner _, j => by simp only [treeKeys]

theorem forestKeys_legs_congr : ∀ (cs : RForest) (j : ℕ), forestKeys Cat lg₁ i s cs j = forestKeys Cat lg₂ i s cs j
  | .nil, j => by simp only [forestKeys]
  | .cons t .nil, j => by simp only [forestKeys, treeKeys_legs_congr t j]
  | .cons t (.cons t' rest), j => by
      simp only [forestKeys, occKeys_legs_congr i hl, treeKeys_legs_congr t (j + 1), forestKeys_legs_congr (.cons t' rest)]
end

omit hl in
include hl in
theorem nodeTextKeys_detached_congr (K : RecordKit)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) (envK : ℕ → List PlusVarKey)
    (t : RTree) (w : ℕ) :
    nodeTextKeys Cat ws lg₁ K rotT envK i (.detached t w) = nodeTextKeys Cat ws lg₂ K rotT envK i (.detached t w) := by
  simp only [nodeTextKeys, detTopKeys, occKeys_legs_congr i hl, treeKeys_legs_congr Cat i _ hl]

end Congr

end SymPlGH.Paper.Section14Composite
