module

public import SymPlGH.Paper.Section14RecordZstarGateReadShapes
public import SymPlGH.Paper.Section14RecordPlusEntrySiteNodes
public import SymPlGH.Paper.Section14RecordZstarGateNames
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPos

/-!
# The frames of the expansion and the kept selections (Section 14.10, Lemma 14.46; Lemma 14.37)

The pieces that the expansion of a node puts around the expressions of its arguments (identities, cups and caps of
ports, transports of currents and the sides of rotations) read well, select well and have no selection
(`PFrame`). The kept selections of a private expression are at forward letters (`SelMaskAt`): this passes to
composites and tensor products with sites concatenated (`selMaskAt_comp`, `selMaskAt_tensor`) and through frames
without variables (`selMaskAt_comp_frameL` and its variants).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- An expression without selections. -/
def NoSel (c : CExpr S) : Prop := ∀ (o q : ℕ) (ls : List (Fin n)), (q, CExpr.select ls) ∉ leavesFrom c o

theorem noSel_comp {f g : CExpr S} (hf : NoSel f) (hg : NoSel g) : NoSel (.comp f g) := fun o q ls h => by
  simp only [leavesFrom, List.mem_append] at h
  rcases h with h | h
  · exact hf _ _ _ h
  · exact hg _ _ _ h

theorem noSel_tensor {f g : CExpr S} (hf : NoSel f) (hg : NoSel g) : NoSel (.tensor f g) := fun o q ls h => by
  simp only [leavesFrom, List.mem_append] at h
  rcases h with h | h
  · exact hf _ _ _ h
  · exact hg _ _ _ h

theorem noSel_atom {d : CExpr S} (hs : ∀ ls, d ≠ .select ls) (hc : ∀ f g, d ≠ .comp f g)
    (ht : ∀ f g, d ≠ .tensor f g) : NoSel d := fun o q ls h => by
  have e : leavesFrom d o = [(o, d)] := by cases d <;> simp_all [leavesFrom]
  rw [e, List.mem_singleton] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj h
  exact hs ls rfl

/-- **The kept selections are at forward letters**: every variable of a selection kept by the sources `src` (counted
from the first variable `vb`) is at a forward letter. -/
def SelMaskAt (ob : Fin n → Bool) (c : CExpr S) (src : List (Option ℕ)) : Prop :=
  ∀ (vb o q : ℕ) (ls : List (Fin n)) (j v : ℕ), (q, CExpr.select ls) ∈ leavesFrom c o →
    ((q, ls.length + j), v) ∈ varLetters c vb o → src[v - vb]? ≠ some none → ∃ a, ls[j]? = some a ∧ ob a = false

variable {ob : Fin n → Bool}

theorem selMaskAt_noSel {c : CExpr S} (h : NoSel c) (src : List (Option ℕ)) : SelMaskAt ob c src :=
  fun _ o q ls _ _ hm => absurd hm (h o q ls)

theorem getElem?_shiftSrc_ne (k : ℕ) (src : List (Option ℕ)) (i : ℕ) :
    (shiftSrc k src)[i]? ≠ some none → src[i]? ≠ some none := by
  intro h h'
  apply h
  simp [shiftSrc, h']

theorem selMaskAt_cat {x y c : CExpr S} {sx sy : List (Option ℕ) × List (Option (Fin d))}
    (hx : SelMaskAt ob x sx.1) (hy : SelMaskAt ob y sy.1) (hl : sx.1.length = nVars x)
    (hleaf : ∀ o, leavesFrom c o = leavesFrom x o ++ leavesFrom y (o + leafCount x))
    (hvar : ∀ vb o, varLetters c vb o = varLetters x vb o ++ varLetters y (vb + nVars x) (o + leafCount x)) :
    SelMaskAt ob c (catSites sx sy).1 := by
  intro vb o q ls j v hm hv hk
  rw [hleaf] at hm
  rw [hvar] at hv
  rcases List.mem_append.mp hv with hv | hv
  · have ⟨h1, h2⟩ := varLetters_bound x vb o _ v hv
    refine hx vb o q ls j v ?_ hv ?_
    · rcases List.mem_append.mp hm with hm | hm
      · exact hm
      · have r1 := varLetters_range x vb o hv
        have r2 := leavesFrom_range y _ _ hm
        simp only at r1 r2; omega
    · intro h; apply hk
      simp only [catSites]
      rw [List.getElem?_append_left (by omega)]; exact h
  · have ⟨h1, h2⟩ := varLetters_bound y _ _ _ v hv
    refine hy (vb + nVars x) (o + leafCount x) q ls j v ?_ hv ?_
    · rcases List.mem_append.mp hm with hm | hm
      · have r1 := varLetters_range y _ _ hv
        have r2 := leavesFrom_range x _ _ hm
        simp only at r1 r2; omega
      · exact hm
    · apply getElem?_shiftSrc_ne sx.2.length
      intro h; apply hk
      simp only [catSites]
      rw [List.getElem?_append_right (by omega), hl, show v - vb - nVars x = v - (vb + nVars x) by omega]
      exact h

theorem selMaskAt_comp {x y : CExpr S} {sx sy : List (Option ℕ) × List (Option (Fin d))}
    (hx : SelMaskAt ob x sx.1) (hy : SelMaskAt ob y sy.1) (hl : sx.1.length = nVars x) :
    SelMaskAt ob (.comp x y) (catSites sx sy).1 :=
  selMaskAt_cat hx hy hl (fun _ => rfl) (fun _ _ => rfl)

theorem selMaskAt_tensor {x y : CExpr S} {sx sy : List (Option ℕ) × List (Option (Fin d))}
    (hx : SelMaskAt ob x sx.1) (hy : SelMaskAt ob y sy.1) (hl : sx.1.length = nVars x) :
    SelMaskAt ob (.tensor x y) (catSites sx sy).1 :=
  selMaskAt_cat hx hy hl (fun _ => rfl) (fun _ _ => rfl)

theorem selMaskAt_frame {x f c : CExpr S} {src : List (Option ℕ)} (hx : SelMaskAt ob x src) (hf : NoSel f)
    (hn : nVars f = 0)
    (hshape : (∀ o, leavesFrom c o = leavesFrom f o ++ leavesFrom x (o + leafCount f)) ∧
        (∀ vb o, varLetters c vb o = varLetters f vb o ++ varLetters x (vb + nVars f) (o + leafCount f)) ∨
      (∀ o, leavesFrom c o = leavesFrom x o ++ leavesFrom f (o + leafCount x)) ∧
        (∀ vb o, varLetters c vb o = varLetters x vb o ++ varLetters f (vb + nVars x) (o + leafCount x))) :
    SelMaskAt ob c src := by
  intro vb o q ls j v hm hv hk
  rcases hshape with ⟨hl, hvr⟩ | ⟨hl, hvr⟩
  · rw [hl] at hm; rw [hvr] at hv
    rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (hf _ _ _)
    rcases List.mem_append.mp hv with hv | hv
    · have := varLetters_bound f vb o _ v hv; omega
    · rw [hn, Nat.add_zero] at hv
      exact hx vb _ q ls j v hm hv hk
  · rw [hl] at hm; rw [hvr] at hv
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hv with hv | hv
      · exact hx vb o q ls j v hm hv hk
      · have := varLetters_bound f _ _ _ v hv; omega
    · exact absurd hm (hf _ _ _)

end Generic

section Catalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws wsE : WordProgram) (ob : Fin P.R.letters → Bool)
  (rootK : CExpr P.R.signature → Prop)

/-- **A frame**: an expression read well, selecting well and without selections. -/
def PFrame (c : CExpr P.R.signature) : Prop :=
  RdGood wsE ob Cat.transLabel rootK c ∧ SelGood c ∧ NoSel c

variable {Cat wsE ob rootK}

theorem frame_atom {d : CExpr P.R.signature} (hr : ∀ a, d ≠ .read a) (hs : ∀ ls, d ≠ .select ls)
    (hc : ∀ f g, d ≠ .comp f g) (ht : ∀ f g, d ≠ .tensor f g) : PFrame Cat wsE ob rootK d :=
  ⟨.atom hr hc ht, .atom hs hc ht, noSel_atom hs hc ht⟩

theorem frame_identity (q : ℕ × Bool) : PFrame Cat wsE ob rootK (.identity q) :=
  frame_atom (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem frame_cup (q : ℕ × Bool) : PFrame Cat wsE ob rootK (.cup q) :=
  frame_atom (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem frame_cap (q : ℕ × Bool) : PFrame Cat wsE ob rootK (.cap q) :=
  frame_atom (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem frame_table (l : ℕ) (s t : ℕ × Bool) : PFrame Cat wsE ob rootK (.table l s t) :=
  frame_atom (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem frame_comp {f g : CExpr P.R.signature} (hf : PFrame Cat wsE ob rootK f) (hg : PFrame Cat wsE ob rootK g) :
    PFrame Cat wsE ob rootK (.comp f g) :=
  ⟨.comp hf.1 hg.1, .comp hf.2.1 hg.2.1, noSel_comp hf.2.2 hg.2.2⟩

theorem frame_tensor {f g : CExpr P.R.signature} (hf : PFrame Cat wsE ob rootK f) (hg : PFrame Cat wsE ob rootK g) :
    PFrame Cat wsE ob rootK (.tensor f g) :=
  ⟨.tensor hf.1 hg.1, .tensor hf.2.1 hg.2.1, noSel_tensor hf.2.2 hg.2.2⟩

theorem frame_idPorts : ∀ L : List (ℕ × Bool), PFrame Cat wsE ob rootK (Cat.idPorts ws L) ∧ nVars (Cat.idPorts ws L) = 0
  | [] => ⟨frame_identity _, rfl⟩
  | [_] => ⟨frame_identity _, rfl⟩
  | _ :: q :: L => by
      obtain ⟨h1, h2⟩ := frame_idPorts (q :: L)
      refine ⟨frame_tensor (frame_identity _) h1, ?_⟩
      simp only [PlusCatalogue.idPorts] at h2 ⊢
      simp only [nVars, CExpr.varKinds, List.length_append] at h2 ⊢
      simp [h2]

theorem frame_cupPorts : ∀ L : List (ℕ × Bool), PFrame Cat wsE ob rootK (Cat.cupPorts ws L) ∧
    nVars (Cat.cupPorts ws L) = 0
  | [] => ⟨frame_identity _, rfl⟩
  | [_] => ⟨frame_cup _, rfl⟩
  | p :: q :: L => by
      obtain ⟨h1, h2⟩ := frame_cupPorts (q :: L)
      refine ⟨frame_comp (frame_cup _) (frame_tensor (frame_identity _) (frame_tensor h1 (frame_identity _))), ?_⟩
      simp only [PlusCatalogue.cupPorts] at h2 ⊢
      simp only [nVars, CExpr.varKinds, List.length_append] at h2 ⊢
      simp [h2]

theorem frame_capPorts : ∀ L : List (ℕ × Bool), PFrame Cat wsE ob rootK (Cat.capPorts ws L) ∧
    nVars (Cat.capPorts ws L) = 0
  | [] => ⟨frame_identity _, rfl⟩
  | [_] => ⟨frame_cap _, rfl⟩
  | p :: q :: L => by
      obtain ⟨h1, h2⟩ := frame_capPorts (q :: L)
      obtain ⟨i1, i2⟩ := frame_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) ws (dualPorts (q :: L))
      obtain ⟨j1, j2⟩ := frame_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) ws (q :: L)
      refine ⟨frame_comp (frame_tensor i1 (frame_tensor (frame_cap _) j1)) h1, ?_⟩
      simp only [PlusCatalogue.capPorts] at h2 ⊢
      simp only [nVars, CExpr.varKinds, List.length_append] at h2 i2 j2 ⊢
      simp [h2, i2, j2]

variable (hob : ∀ x : ℕ, ob (P.X.letterOf (x, false)) = false)
include hob

theorem frame_transB (a : ℕ × Bool) (M : ℕ) : PFrame Cat wsE ob rootK (Cat.transB ws a M) := by
  refine ⟨.trans (hob _), .comp (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    (.tensor (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
      (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))),
    noSel_comp (noSel_atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
      (noSel_tensor (noSel_atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
        (noSel_atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)))⟩

theorem frame_transF : ∀ (L : List (ℕ × Bool)) (M : ℕ), PFrame Cat wsE ob rootK (Cat.transF ws L M)
  | [], _ => frame_identity _
  | [a], M => frame_transB ws hob a M
  | a :: b :: L, M =>
      frame_comp (frame_tensor (frame_identity _) (frame_transF (b :: L) M))
        (frame_tensor (frame_transB ws hob _ _) (frame_idPorts ws (b :: L)).1)

theorem frame_sideCore (D : List (ℕ × Bool)) (wires tgtWires : List Item) {x : CExpr P.R.signature}
    (hx : PFrame Cat wsE ob rootK x) : PFrame Cat wsE ob rootK (Cat.sideCore ws D wires tgtWires x) := by
  have hid := fun L => (frame_idPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) ws L).1
  have hcu := fun L => (frame_cupPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) ws L).1
  have hca := fun L => (frame_capPorts (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) ws L).1
  have htr := frame_transF (Cat := Cat) (wsE := wsE) (ob := ob) (rootK := rootK) ws hob
  unfold PlusCatalogue.sideCore
  split
  · exact hid D
  · split
    · split_ifs
      · exact frame_comp (frame_tensor (frame_identity _) (frame_tensor (hid D) (frame_cup _)))
          (frame_comp (frame_tensor (frame_identity _) (frame_tensor (htr D _) (frame_identity _)))
            (frame_tensor (frame_cap _) (frame_tensor (hid D) (frame_identity _))))
      · exact hx
    · split_ifs
      · exact frame_comp (frame_tensor (hcu D) (frame_tensor (frame_identity _) (hid D)))
          (frame_comp (frame_tensor (hid D) (frame_tensor (htr _ _) (hid D)))
            (frame_tensor (hid D) (frame_tensor (frame_identity _) (hca D))))
      · exact hx
    · exact hx
  · exact hx

end Catalogue

end SymPlGH.Paper.Section14Record
