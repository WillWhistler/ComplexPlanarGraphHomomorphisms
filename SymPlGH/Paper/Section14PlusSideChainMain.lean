module

public import SymPlGH.Paper.Section14PlusSideChainTF
public import SymPlGH.Paper.Section14PlusRotateNodeSim

/-!
# A side of the expansion is the chain of its side: the induction on the ports (Lemma 14.43 with Lemma 14.36)

The transport past the ports `D` with its current legs bent and the chain of the blocks of the ports, keyed by
`transFKeys` and `chainKeys`, code alike expressions (`chain_main`), by induction on the ports: at the first port the
reader after the port moves to the dual current (`T_head`), the bent transport splits along the current after the port
(`alike_bendC_split`), the block of the port has its reader at the inclusion (`cblock_law`) and is the bent table of the
port (`port_law`), and the rest is the induction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record.CodedE

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {d : ℕ} {Dt : PTData P.R.signature d}

/-- **A coding at one valuation gives a coding at every valuation.** -/
theorem CodesA.revalue {n : ℕ} {S : CouponSignature n} {Dt : PTData S d} {X : CompressedExpansion S}
    {pw : WordProgram} {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey} {u v : List (Fin n)}
    {x : CodedE Dt u v} (h : CodesA (Dt := Dt) (X := X) (ws := pw) c α ks x) (α' : PlusVarKey → Option (Fin d)) :
    ∃ (u' v' : List (Fin n)) (y : CodedE Dt u' v'), CodesA (Dt := Dt) (X := X) (ws := pw) c α' ks y := by
  obtain ⟨u₀, v₀, z, ⟨ps, he, hl, -⟩, -⟩ := h
  exact ⟨_, _, _, CodesA.of_codesC (codesC_ofKeys he hl)⟩

/-- **An inclusion or its adjoint at a wire spelled as a dual current, with the list `1` or nothing prescribed, is
free.** -/
theorem occC_alike_free_wl {listOne : Fin d}
    (hL : ∀ (s : Bool) (c : Letter) (N : ℕ) (k : Fin P.R.signature.coupons), Cat.wl c = [(N, true)] →
      (Cat.inclusion s c = some k ∨ Cat.inclusionAdj s c = some k) → ∀ ρ : Dt.H,
        Dt.den ρ (Expr.coupon k) (fun j => if j = 0 then some (Dt.occMove ρ listOne) else none) =
          Dt.den ρ (Expr.coupon k) noCodes)
    {s : Bool} {c : Letter} {N : ℕ} {k : Fin P.R.signature.coupons} (hc : Cat.wl c = [(N, true)])
    (hk : Cat.inclusion s c = some k ∨ Cat.inclusionAdj s c = some k) {o : Option (Fin d)}
    (ho : o = none ∨ o = some listOne) : (occC (Dt := Dt) k o).Alike (free (Expr.coupon k)) := by
  refine alike_of_den fun ρ => ?_
  unfold den occC free
  dsimp only
  rcases ho with rfl | rfl
  · congr 1
    funext j
    split_ifs <;> rfl
  · exact hL s c N k hc hk ρ

/-- **The pieces of a seam** at the current `K`: a wire `c` spelled `(K, true)` with its inclusion `kI` and adjoint
`kA`, the local tensors at the counters `ji`, `ja` of the node `i`. -/
def SeamPieces (i ji ja : ℕ) (s : Bool) (K : ℕ) (sm : RotSide P) : Prop :=
  ∃ (c : Letter) (kI kA : Fin P.R.signature.coupons), Cat.wl c = [(K, true)] ∧ Cat.inclusion s c = some kI ∧
    Cat.inclusionAdj s c = some kA ∧ sm.incl = occPiece Cat ws leg i ji kI (Cat.wl c) (colourPair Cat s) ∧
    sm.adj = occPiece Cat ws leg i ja kA (colourPair Cat s) (Cat.wl c)

/-- **The seams of a chain past the ports `D`**, at the currents `M` transported past the later ports. -/
def SeamsOK (i ji ja : ℕ) (s : Bool) : List (Option (RotSide P)) → List (ℕ × Bool) → ℕ → Prop
  | _, [_], _ => True
  | some sm :: ss, _ :: q' :: L, M => SeamPieces Cat ws leg i ji ja s (Cat.trF ws (q' :: L) M) sm ∧
      SeamsOK i ji ja s ss (q' :: L) M
  | _, _, _ => False

/-- **The keys of a chain past the ports `D`** from the seam `m`: the reader and the list of the inclusion, the list of
the adjoint of the next seam, and so on; at the last port the list of the adjoint `jadj` of the side. -/
def chainKeys (i : ℕ) (s : Bool) (jA jI : ℕ → ℕ) (jadj : ℕ) : ℕ → PlusVarKey → List (ℕ × Bool) → List PlusVarKey
  | m, ι, [_] => [.trans i s m, ι, .rot i jadj none]
  | m, ι, _ :: q' :: L => [.trans i s m, ι, .rot i (jA (m + 1)) none] ++
      chainKeys i s jA jI jadj (m + 1) (.rot i (jI (m + 1)) none) (q' :: L)
  | _, _, [] => []

theorem block_varCount {i ji ja : ℕ} (hlegs : ∀ j o a, leg i j o a =
      if j < 2 ∧ o = 0 then .read (P.X.letterOf a) else .identity (Cat.leafAddr ws a, false))
    (hji : ji < 2) (hja : ¬ ja < 2) (s : Bool) (k k' : Fin P.R.signature.coupons) {c : Letter} {x : Letter}
    (hc : Cat.wl c = [x]) (w : Word) (q : ℕ × Bool) :
    CExpr.varCount (rotBlockE Cat ws s (occPiece Cat ws leg i ji k (Cat.wl c) (colourPair Cat s))
      (occPiece Cat ws leg i ja k' (colourPair Cat s) w) q) = 3 := by
  have h1 := readsAt_varCount_id Cat ws leg hlegs hja 2 w
  simp only [rotBlockE, occPiece, PlusCatalogue.wrapOcc, hc, colourPair, PlusCatalogue.readsAt, hlegs, hji, hja,
    and_true, and_false, List.length_cons, List.length_nil, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
    Nat.reduceAdd, CExpr.varCount, crossRight_varCount, crossDualExpr_varCount, idPorts_varCount] at h1 ⊢
  simp [h1]

/-- **The induction on the ports**: the transport past the ports with its current legs bent and the chain of the
blocks of the ports code alike expressions. -/
theorem chain_main {listOne : Fin d} {dimE : ℕ → ℕ} {i : ℕ} (hH : RotSideHyps Cat ws leg Dt listOne dimE i)
    (hcl : Cat.BankClosed) (s sk : Bool) {ji ja : ℕ} (hji : ji < 2) (hja : ¬ ja < 2) (jA jI : ℕ → ℕ)
    (α : PlusVarKey → Option (Fin d)) (hα : ∀ j', α (.rot i j' none) = none ∨ α (.rot i j' none) = some listOne) :
    ∀ (D : List (ℕ × Bool)) (m M : ℕ) (cI : Letter) (kI : Fin P.R.signature.coupons) (ι₀ : PlusVarKey)
      (cA : Letter) (kA : Fin P.R.signature.coupons) (ss : List (Option (RotSide P)))
      {u v u' v' : List (Fin P.R.letters)} {x : CodedE Dt u v} {y : CodedE Dt u' v'},
      D ≠ [] → Cat.bank M → Cat.wl cI = [(Cat.trF ws D M, true)] → Cat.inclusion s cI = some kI →
      (α ι₀ = none ∨ α ι₀ = some listOne) → Cat.wl cA = [(M, true)] → Cat.inclusionAdj s cA = some kA →
      SeamsOK Cat ws leg i ji ja s ss D M →
      CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws)
        (Section14Record.bendE Cat ws D (Cat.trF ws D M) M (Cat.transF ws D M)) α (transFKeys i sk m D.length) x →
      CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws)
        (rotChainE Cat ws s (occPiece Cat ws leg i ji kI (Cat.wl cI) (colourPair Cat s)) ss
          (occPiece Cat ws leg i ja kA (colourPair Cat s) (Cat.wl cA)) D) α (chainKeys i sk jA jI ja m ι₀ D) y →
      x.Alike y
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, hD, _, _, _, _, _, _, _, _, _ => absurd rfl hD
  | [q], m, M, cI, kI, ι₀, cA, kA, ss, u, v, u', v', x, y, _, hM, hcI, hkI, hι₀, hcA, hkA, _, hx, hy => by
      obtain ⟨z, cupM, capN, hz, ccup, ccap, hxe⟩ := T_head Cat ws leg hH hcl i sk α [] q M m hM hx
      obtain ⟨-, -, cz⟩ | ⟨hL, -⟩ := hz
      swap
      · exact absurd rfl hL
      have hy' : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (rotBlockE Cat ws s
          (occPiece Cat ws leg i ji kI (Cat.wl cI) (colourPair Cat s))
          (occPiece Cat ws leg i ja kA (colourPair Cat s) (Cat.wl cA)) q) α [.trans i sk m, ι₀, .rot i ja none] y := by
        simpa only [rotChainE, chainKeys] using hy
      obtain ⟨_, _, y₀, hy₀⟩ := CodesA.revalue hy' (fun _ => none)
      have hoc := (occC_alike_free_wl Cat hH.listOne hcI (Or.inl hkI) hι₀).trans
        (occC_alike_free_wl (Dt := Dt) Cat hH.listOne hcI (Or.inl hkI) (Or.inl rfl)).symm
      have hoc' := (occC_alike_free_wl Cat hH.listOne hcA (Or.inr hkA) (hα ja)).trans
        (occC_alike_free_wl (Dt := Dt) Cat hH.listOne hcA (Or.inr hkA) (Or.inl rfl)).symm
      obtain ⟨W, V, Zy, hyZ, hZ⟩ := cblock_law Cat ws leg hH.legs hji hja hcI hoc hoc' hy' hy₀
      have hW : (Cat.pws ws [q]).map P.X.letterOf = (portWordAt (Cat.plusProgram ws) q).map P.X.letterOf := by
        simp [PlusCatalogue.pws]
      have h1 : (Cat.pws ws [q]).map P.X.letterOf ++ [P.X.letterOf (M, false)] =
          (portWordAt (Cat.plusProgram ws) q).map P.X.letterOf ++ [P.X.letterOf (M, false)] := by rw [hW]
      have h2 : [P.X.letterOf (Cat.trF ws [q] M, false)] ++ (Cat.pws ws [q]).map P.X.letterOf =
          [P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) q) M, false)] ++
            (portWordAt (Cat.plusProgram ws) q).map P.X.letterOf := by rw [hW]; rfl
      have hp := port_law Cat ws leg hH hcl hM hkI hkA hcI hcA
        (CodesA.nil_indep (cz.alike (alike_cast h1 h2 z).symm) (fun _ => none))
        (CodesA.nil_indep ccup _) (CodesA.nil_indep ccap _) hy₀
      have hB := (alike_bendC_congr _ _ _ _ hW (alike_cast h1 h2 z).symm (Alike.refl _)
        (Alike.refl _)).trans (hp.trans hZ.symm)
      have hWW : (Cat.pws ws [q]).map P.X.letterOf ++ [] = W := by
        have e := hB.1
        simp at e
        simpa using e.2
      refine hxe.trans (Alike.trans ?_ hyZ.symm)
      exact Alike.comp (Alike.tensor (Alike.refl _) (alike_idW_of_eq hWW)) hB
  | q :: q' :: L, m, M, cI, kI, ι₀, cA, kA, ss, u, v, u', v', x, y, _, hM, hcI, hkI, hι₀, hcA, hkA, hss, hx, hy => by
      obtain ⟨z, cupM, capN, hz, ccup, ccap, hxe⟩ := T_head Cat ws leg hH hcl i sk α (q' :: L) q M m hM hx
      obtain ⟨hL, -⟩ | ⟨-, tb, X2, ftb, ctb, cX2, hzs⟩ := hz
      · exact absurd hL (List.cons_ne_nil _ _)
      have hK := Cat.bank_trF (ws := ws) hcl (q' :: L) M hM
      have hKf := (hcl [] _ hK).2
      have hKt : (Cat.trF ws (q' :: L) M, true) ∈ Cat.letters := by simpa using Cat.letters_dual _ hKf
      have hN := Cat.bank_trF (ws := ws) hcl (q :: q' :: L) M hM
      have hNf := (hcl [] _ hN).2
      have hMf := (hcl [] M hM).2
      have hMt : (M, true) ∈ Cat.letters := by simpa using Cat.letters_dual _ hMf
      obtain ⟨cupK, fcupK, ccupK⟩ := codesA_cup_mk (Dt := Dt) Cat ws hH.pieces hKf
      obtain ⟨capK, fcapK, ccapK⟩ := codesA_cap_mk (Dt := Dt) Cat ws hH.pieces hKf
      obtain ⟨capN0, fcapN0, ccapN0⟩ := codesA_cap_mk (Dt := Dt) Cat ws hH.pieces hNf
      have hcapN : capN.Alike capN0 := SymPlGH.Paper.Section14Record.CodesA.alike_of ccap (ccapN0 α)
      have snake := snake_alike Cat ws leg hH hKf (ccupK _) (ccapK _)
      have hWD := pws_cons' Cat ws q (q' :: L)
      have hT2 := alike_bendC_split _ _ _ _ _ _ _ _ tb ftb X2 cupM cupK fcupK capN0 fcapN0 capK fcapK snake
      have hcongr := alike_bendC_congr _ _ _ _ hWD hzs (Alike.refl cupM) hcapN
      have hxR := codesA_bendE_mk Cat ws (D := q' :: L) hKt hMt cX2 ccup (ccapK α)
      -- the chain
      rcases ss with _ | ⟨_ | sm, ss'⟩
      · exact hss.elim
      · exact hss.elim
      obtain ⟨c', kI', kA', hc', hkI', hkA', hsmI, hsmA⟩ := hss.1
      simp only [rotChainE, chainKeys, hsmI, hsmA] at hy
      have hl3 : [PlusVarKey.trans i sk m, ι₀, PlusVarKey.rot i (jA (m + 1)) none].length =
          CExpr.varCount (CExpr.tensor (rotBlockE Cat ws s
            (occPiece Cat ws leg i ji kI (Cat.wl cI) (colourPair Cat s))
            (occPiece Cat ws leg i ja kA' (colourPair Cat s) (Cat.wl c')) q) (Cat.idPorts ws (q' :: L))) := by
        show 3 = _ + _
        rw [block_varCount Cat ws leg hH.legs hji hja s kI kA' hcI, idPorts_varCount]
      obtain ⟨_, _, _, yA, yR, hA, hR, e1⟩ := hy.comp_inv hl3
      obtain ⟨_, _, _, _, yB, yP, hB, hP, e2⟩ := (show CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) _ α
        ([PlusVarKey.trans i sk m, ι₀, PlusVarKey.rot i (jA (m + 1)) none] ++ []) yA from hA).tensor_inv
        (by rw [block_varCount Cat ws leg hH.legs hji hja s kI kA' hcI]; rfl)
      obtain ⟨_, _, _, _, yQ, yC, hQ, hC, e3⟩ := (show CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) _ α
        ([] ++ chainKeys i sk jA jI ja (m + 1) (PlusVarKey.rot i (jI (m + 1)) none) (q' :: L)) yR from hR).tensor_inv
        (idPorts_varCount Cat ws [q]).symm
      have eP := (codesA_idPorts_inv Cat ws hP).2
      have eQ := (codesA_idPorts_inv Cat ws hQ).2
      have hIH := chain_main hH hcl s sk hji hja jA jI α hα (q' :: L) (m + 1) M c' kI' (.rot i (jI (m + 1)) none) cA kA
        ss' (List.cons_ne_nil _ _) hM hc' hkI' (hα _) hcA hkA hss.2 hxR hC
      obtain ⟨_, _, y₀, hy₀⟩ := CodesA.revalue hB (fun _ => none)
      have hoc := (occC_alike_free_wl Cat hH.listOne hcI (Or.inl hkI) hι₀).trans
        (occC_alike_free_wl (Dt := Dt) Cat hH.listOne hcI (Or.inl hkI) (Or.inl rfl)).symm
      have hoc' := (occC_alike_free_wl Cat hH.listOne hc' (Or.inr hkA') (hα (jA (m + 1)))).trans
        (occC_alike_free_wl (Dt := Dt) Cat hH.listOne hc' (Or.inr hkA') (Or.inl rfl)).symm
      obtain ⟨W, V, Zy, hyZ, hZ⟩ := cblock_law Cat ws leg hH.legs hji hja hcI hoc hoc' hB hy₀
      have hp := port_law Cat ws leg hH hcl hK hkI hkA' hcI hc' (CodesA.nil_indep ctb (fun _ => none))
        (ccupK _) (ccapN0 _) hy₀
      have hZB := hZ.trans hp.symm
      have hW2 : W ++ (Cat.pws ws (q' :: L)).map P.X.letterOf = (Cat.pws ws (q :: q' :: L)).map P.X.letterOf ++ [] := by
        have e := hZB.1
        simp at e
        rw [e.2, hWD]
        simp
      have h3 := hcongr.trans hT2
      have hXw : (Cat.pws ws (q :: q' :: L)).map P.X.letterOf ++ [] =
          ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf ++ []) ++ (Cat.pws ws (q' :: L)).map P.X.letterOf := by
        rw [hWD]; simp
      refine hxe.trans ((Alike.comp (x' := ((rdC (P.X.letterOf (Cat.trF ws (q :: q' :: L) M, true))
        (α (.trans i sk m))).tensor (idW (((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf ++ []) ++
          (Cat.pws ws (q' :: L)).map P.X.letterOf)))) (Alike.tensor (Alike.refl _) (alike_idW_of_eq hXw)) h3).trans ?_)
      unfold compC
      refine (alike_comp_assoc _ _ _).symm.trans (Alike.trans ?_ e1.symm)
      refine Alike.symm (Alike.comp ?_ ?_)
      · refine e2.trans ((Alike.tensor hyZ eP).trans ((alike_tensor_comp_id _ _).trans (Alike.comp ?_
          (Alike.tensor hZB (Alike.refl _)))))
        exact (alike_tensor_assoc _ _ _).trans (Alike.tensor (Alike.refl _) ((alike_idW_tensor_idW _ _).trans
          (alike_idW_of_eq (hW2.trans hXw))))
      · exact e3.trans ((Alike.tensor (eQ.trans (alike_idW_of_eq (by simp [PlusCatalogue.pws]))) hIH.symm).trans
          (alike_cast _ _ _).symm)

end SymPlGH.Paper.Section14Composite
