/-
  Teorema #767 de MILO — Extracto puro verificado en Lean 4.36.0
  Fuente en el repositorio MILO:
    FORMAL_N3/AuditoriaSeccion8_42.lean (líneas 34–40, Sección 8.42)
  Autor del proyecto MILO: Guillermo Antonio Rojas Avilés (Honda, Tolima, Colombia)
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_42

/-- Teorema #767 de MILO: en `N_* = 17` con `m_G = 25`, de `25 * G = 9 * K_A^2 + L_A^2`
    y `25 * G < 153 * F2`, se obtiene `K_A^2 < 17 * F2`. -/
theorem cota_KA_sq_en_N17_mG25
    (G K_A L_A F2 : Int)
    (h_norma : 25 * G = 9 * K_A ^ 2 + L_A ^ 2)
    (h_win : 25 * G < 153 * F2) :
    K_A ^ 2 < 17 * F2 := by
  have hL : 0 ≤ L_A ^ 2 := by
    have hmul : 0 ≤ L_A * L_A := by
      by_cases h0 : 0 ≤ L_A
      · exact Int.mul_nonneg h0 h0
      · have hneg : 0 ≤ (-L_A) * (-L_A) := Int.mul_nonneg (by omega) (by omega)
        have heq : (-L_A) * (-L_A) = L_A * L_A := by grind
        omega
    have hsq : L_A ^ 2 = L_A * L_A := by grind
    omega
  omega

#print axioms cota_KA_sq_en_N17_mG25

end CuadradosMagicos3x3.Nivel3.Seccion8_42
