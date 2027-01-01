module

public import SymPlGH.Decision.Compile.Bal.RowsLeaf

/-!
# The decoded readings of a certificate in row form at any bracketing of the tested word

See Section 43. Under the identities of a passing certificate (`RowCert`) and the
span of the listed terms at the tested words (`RowsHS`), every physical map after a leaf, landing on any
bracketing of the tested word, has its flat matrix in the tested span (`cert_dec`): it is `M_ℓ · read f ·
M_{r_a}` for a generated map `f` (`rowDec`), after a coherence map with the identity as literal matrix
(`litGen_canon`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.RowsCert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows
open RowsTok RowsEnc RowsCoh RowsLit SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Decision.Spaces.Pair (wmap)

section Proofs

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {lay : RowsLayout}
variable {Λ κ : Type} {φ : Λ ⊕ κ → s.Sym ⊕ s.Rem} {nL : Λ ⊕ κ → ℕ}

local notation "ws" => SymPlGH.Decision.Diagram.wsize nL
local notation "Lt" => letterOn (Λ ⊕ κ) nL

/-- The leaf of a passing certificate is the literal state of its slot. -/
theorem toFM_leafMap (hC : RowCert M Dt lay φ nL) (a : LeafIdx lay) :
    toFM (leafMap φ A nL a) = s.mat A a.1.1 := by
  obtain ⟨hi1, -⟩ := dec_input hC a.2
  have hsz : ws (leafWord φ a) = s.rows a.1.1 := by
    rw [leafWord, ← wsE_canon hC, wlistL_canonL, ← hi1]
  rw [leafMap, toFM_ofFMOn, osize_real, osize_unit, hsz, ← hC.leafCols a.1 a.2, ← mat_eq_fbox rfl rfl]

/-- The literal size of the word of a leaf is the size of its slot. -/
theorem wsize_leafWord (hC : RowCert M Dt lay φ nL) (a : LeafIdx lay) : ws (leafWord φ a) = s.rows a.1.1 := by
  obtain ⟨hi1, -⟩ := dec_input hC a.2
  rw [leafWord, ← wsE_canon hC, wlistL_canonL, ← hi1]

/-- **The decoded readings of physical maps after leaves**, at any bracketing `W₀` of the tested word. -/
theorem cert_dec (hC : RowCert M Dt lay φ nL) {w₀ : List (Λ ⊕ κ)} (hw₀ : w₀.map (mcode ∘ φ) = lay.2.2.1)
    {W₀ : Word (Λ ⊕ κ)} (hW₀ : wlistL W₀ = w₀) (S : Set FM) (hHS : RowsHS M Dt lay S) :
    ∀ (a : LeafIdx lay) (B : real Lt (leafWord φ a) ⟶ real Lt W₀), LPh nL (PhysBase A lay nL φ) B →
      toFM (leafMap φ A nL a ≫ B) ∈ Submodule.span ℂ S := by
  have hW := wordEnc_of M hC.extra hC.sizes hC.basis hC.eta_rows hC.eta_cols hC.lu hC.ru hC.lu0 hC.ru0
  have hn := hC.hn
  -- the decoding at the right-nested tested word
  have hdec := rowDec φ hC.datum hC.checks hW hn (PhysBase A lay nL φ)
    (physBase_generated M φ hC.extra hC.datum hC.checks hC.sizes hC.eta_rows hC.eta_cols hC.intw hC.cat hW hn)
    (W₀ := canonL w₀) (s.mat A lay.1.2.1) ?_ (leafWord φ (lay := lay)) (leafMap φ A nL) S ?_
  · intro a B hB
    have c := (coh_of_wlistL (nL := nL) (base := PhysBase A lay nL φ) (X := W₀) (Y := canonL w₀)
      (by rw [wlistL_canonL, hW₀]))
    let Cm : real Lt W₀ ⟶ real Lt (canonL w₀) := ofFMOn (fid (ws W₀))
    have hCm : toFM Cm = fid (ws W₀) := by
      rw [toFM_ofFMOn, osize_real, osize_real, ← c.1]; exact fbox_of_boxed (boxed_fid _)
    have hB' : LPh nL (PhysBase A lay nL φ) (B ≫ Cm) := by
      unfold LPh at hB ⊢
      rw [toFM_comp, osize_real, osize_real, osize_real, hCm]
      have h2 : LitGen nL (PhysBase A lay nL φ) W₀ (canonL w₀) (fid (ws W₀)) := c.2
      exact LitGen.comp hB h2
    have h := hdec a (B ≫ Cm) hB'
    have hbB : Boxed (ws W₀) (ws (leafWord φ a)) (toFM B) := by
      have := boxed_toFM B
      rwa [osize_real, osize_real] at this
    have e : toFM (leafMap φ A nL a ≫ B ≫ Cm) = toFM (leafMap φ A nL a ≫ B) := by
      rw [toFM_comp, toFM_comp, hCm, toFM_comp, osize_real, osize_real, osize_real, osize_unit, ← c.1,
        fmul_fid_left hbB]
    rwa [e] at h
  · rw [wmap_canonL]
    obtain ⟨h1, h2⟩ := wenc_carrier M (A := A) (L := lay.1.2.2.2.2) (s.mat A lay.1.1) (canonL (w₀.map φ))
      (by rw [wlistL_canonL]; exact carrier_map w₀)
    rw [h1, h2]
    exact (decLeft hC hw₀).2
  · intro a
    have hcodesA : ((litList φ a.1.2.2).map φ).map mcode = a.1.2.2 := by
      rw [List.map_map]; exact litList_spec φ (hC.leafCodes a.1 a.2)
    have hcodes0 : (w₀.map φ).map mcode = lay.2.2.1 := by rw [List.map_map]; exact hw₀
    have h := hHS a.1 a.2
    rw [← hcodesA, canonG_map, ← hcodes0, canonG_map] at h
    obtain ⟨-, hi2⟩ := dec_input hC a.2
    have hWa : wmap φ (leafWord φ a) = canonL ((litList φ a.1.2.2).map φ) := wmap_canonL φ _
    rw [hWa, wmap_canonL]
    obtain ⟨h1, h2⟩ := wenc_carrier M (A := A) (L := lay.1.2.2.2.2) (s.mat A lay.1.1)
      (canonL ((litList φ a.1.2.2).map φ)) (by rw [wlistL_canonL]; exact carrier_map _)
    obtain ⟨h3, -⟩ := wenc_carrier M (A := A) (L := lay.1.2.2.2.2) (s.mat A lay.1.1) (canonL (w₀.map φ))
      (by rw [wlistL_canonL]; exact carrier_map w₀)
    intro f hf
    rw [h1, h2, h3, toFM_leafMap hC, ← hi2, ← (decLeft hC hw₀).1]
    exact h f hf

end Proofs

end SymPlGH.Decision.Compile.Bal.RowsCert
