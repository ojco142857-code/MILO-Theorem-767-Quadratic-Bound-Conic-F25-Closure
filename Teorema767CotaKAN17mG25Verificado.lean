/-
  Teorema #767 de MILO — Objetivo Lake verificado con motores estructurales
  Importa el extracto puro `Teorema767CotaKAN17mG25` y certifica:
    1. `puente_identidad_conica_N17_mG25`: identidades exactas de `N_* = 17, m_G = 25`.
    2. `encajonamiento_completo_N17_mG25`: `F^2 < K_A^2 < 17 * F^2` y `L_A^2 < 16 * F^2`.
    3. `conica_reducida_1800_y_cota_F43`: reducción `1800 * u96^2 + l4^2 = F^2` y cota `43 ≤ F`.
    4. `cierre_F25_mG25_767`: imposibilidad incondicional de `m_G = 25` en `F = 25, N_* = 17`.
    5. `agudeza_y_necesidad_767` (`0` axiomas): saturación del borde `25 * G = 153 * F2` y
       testigo exacto de optimalidad `1800 * 1^2 + 7^2 = 43^2`.
    6. `teorema_maestro_767`: síntesis unificada del paquete.
-/

import Teorema767CotaKAN17mG25

namespace MILO.Teorema767

open CuadradosMagicos3x3.Nivel3.Seccion8_42

private theorem sq_nonneg_int (x : Int) : 0 ≤ x ^ 2 := by
  have hmul : 0 ≤ x * x := by
    by_cases h0 : 0 ≤ x
    · exact Int.mul_nonneg h0 h0
    · have hneg : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
      have heq : (-x) * (-x) = x * x := by grind
      omega
  have hsq : x ^ 2 = x * x := by grind
  omega

private theorem sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : 0 < x ^ 2 := by
  have hle : 0 ≤ x ^ 2 := sq_nonneg_int x
  have hne : x ^ 2 ≠ 0 := by
    intro h0
    have hmul : x * x = 0 := by
      have hsq : x ^ 2 = x * x := by grind
      omega
    rcases Int.mul_eq_zero.mp hmul with h1 | h1 <;> exact hx h1
  omega

/-- Motor 1: puente algebraico exacto en `N_* = 17, m_G = 25`.
    De `25 * G = 9 * K_A^2 + L_A^2`, `25 * G = 17 * F^2 + 8 * K_A^2` y `G = u_tilde^2 + F^2`
    se deducen las tres identidades fundamentales de la Sección 8.42. -/
theorem puente_identidad_conica_N17_mG25
    (G u_tilde K_A L_A F : Int)
    (h_norma : 25 * G = 9 * K_A ^ 2 + L_A ^ 2)
    (h_eq : 25 * G = 17 * F ^ 2 + 8 * K_A ^ 2)
    (h_G : G = u_tilde ^ 2 + F ^ 2) :
    K_A ^ 2 + L_A ^ 2 = 17 * F ^ 2 ∧
    25 * u_tilde ^ 2 + 8 * L_A ^ 2 = 128 * F ^ 2 ∧
    25 * u_tilde ^ 2 + 8 * F ^ 2 = 8 * K_A ^ 2 := by
  refine ⟨by omega, by omega, by omega⟩

/-- Motor 2: encajonamiento completo de `K_A^2` y `L_A^2` en `N_* = 17, m_G = 25`,
    invocando directamente el Teorema #767 (`cota_KA_sq_en_N17_mG25`). -/
theorem encajonamiento_completo_N17_mG25
    (G u_tilde K_A L_A F : Int)
    (h_norma : 25 * G = 9 * K_A ^ 2 + L_A ^ 2)
    (h_eq : 25 * G = 17 * F ^ 2 + 8 * K_A ^ 2)
    (h_G : G = u_tilde ^ 2 + F ^ 2)
    (hu : u_tilde ≠ 0)
    (hL : L_A ≠ 0) :
    F ^ 2 < K_A ^ 2 ∧ K_A ^ 2 < 17 * F ^ 2 ∧ L_A ^ 2 < 16 * F ^ 2 := by
  have ⟨hsum, _, hKA8⟩ := puente_identidad_conica_N17_mG25 G u_tilde K_A L_A F h_norma h_eq h_G
  have hu2 : 0 < u_tilde ^ 2 := sq_pos_of_ne_zero u_tilde hu
  have hL2 : 0 < L_A ^ 2 := sq_pos_of_ne_zero L_A hL
  have hwin : 25 * G < 153 * (F ^ 2) := by omega
  have h_upper : K_A ^ 2 < 17 * F ^ 2 := cota_KA_sq_en_N17_mG25 G K_A L_A (F ^ 2) h_norma hwin
  have h_lower : F ^ 2 < K_A ^ 2 := by omega
  have h_LA : L_A ^ 2 < 16 * F ^ 2 := by omega
  exact ⟨h_lower, h_upper, h_LA⟩

/-- Motor 3: reducción exacta de la cónica `25 * u_tilde^2 + 8 * L_A^2 = 128 * F^2`
    bajo `u_tilde = 96 * u96` y `L_A = 4 * l4` hacia `1800 * u96^2 + l4^2 = F^2`,
    implicando `1800 < F^2` y `43 ≤ F` (para `0 ≤ F` y `u96 ≠ 0`). -/
theorem conica_reducida_1800_y_cota_F43
    (u_tilde L_A u96 l4 F : Int)
    (h_conica : 25 * u_tilde ^ 2 + 8 * L_A ^ 2 = 128 * F ^ 2)
    (hu_div : u_tilde = 96 * u96)
    (hL_div : L_A = 4 * l4)
    (hu96 : u96 ≠ 0)
    (hF_nn : 0 ≤ F) :
    1800 * u96 ^ 2 + l4 ^ 2 = F ^ 2 ∧ 1800 < F ^ 2 ∧ 43 ≤ F := by
  have hred : 1800 * u96 ^ 2 + l4 ^ 2 = F ^ 2 := by
    have h1 : 128 * (1800 * u96 ^ 2 + l4 ^ 2) = 128 * F ^ 2 := by
      have hsq1 : u_tilde ^ 2 = 9216 * u96 ^ 2 := by rw [hu_div]; grind
      have hsq2 : L_A ^ 2 = 16 * l4 ^ 2 := by rw [hL_div]; grind
      omega
    omega
  have hu2 : 1 ≤ u96 ^ 2 := by
    have hp := sq_pos_of_ne_zero u96 hu96
    omega
  have hl2 : 0 ≤ l4 ^ 2 := sq_nonneg_int l4
  have h1800 : 1800 < F ^ 2 := by
    by_cases hl0 : l4 = 0
    · have hF2 : F ^ 2 = 1800 * u96 ^ 2 := by rw [hl0] at hred; omega
      -- Si u96^2 = 1, F^2 = 1800 es imposible porque 42^2 = 1764 < 1800 < 1849 = 43^2
      by_cases h42 : F ≤ 42
      · have hle : F ^ 2 ≤ 42 * 42 := by
          have hmul : F * F ≤ 42 * 42 := Int.mul_le_mul h42 h42 hF_nn (by omega)
          simpa [Int.pow_succ, Int.pow_zero] using hmul
        omega
      · have hge : 43 * 43 ≤ F ^ 2 := by
          have h43 : 43 ≤ F := by omega
          have hmul : 43 * 43 ≤ F * F := Int.mul_le_mul h43 h43 (by omega) hF_nn
          simpa [Int.pow_succ, Int.pow_zero] using hmul
        omega
    · have hlp := sq_pos_of_ne_zero l4 hl0
      omega
  have h43 : 43 ≤ F := by
    by_cases hge : 43 ≤ F
    · exact hge
    · have hle42 : F ≤ 42 := by omega
      have hle : F ^ 2 ≤ 42 * 42 := by
        have hmul : F * F ≤ 42 * 42 := Int.mul_le_mul hle42 hle42 hF_nn (by omega)
        simpa [Int.pow_succ, Int.pow_zero] using hmul
      omega
  exact ⟨hred, h1800, h43⟩

/-- Motor 4: cierre incondicional del caso `m_G = 25` en `F = 25, N_* = 17`. -/
theorem cierre_F25_mG25_767
    (u_tilde L_A u96 l4 : Int)
    (h_conica : 25 * u_tilde ^ 2 + 8 * L_A ^ 2 = 128 * (25 : Int) ^ 2)
    (hu_div : u_tilde = 96 * u96)
    (hL_div : L_A = 4 * l4)
    (hu96 : u96 ≠ 0) :
    False := by
  have ⟨_, _, h43⟩ := conica_reducida_1800_y_cota_F43 u_tilde L_A u96 l4 25 h_conica hu_div hL_div hu96 (by omega)
  omega

/-- Motor 5 (`0` axiomas): saturación exacta del borde del Teorema #767
    (`25 * 2601 = 9 * 85^2 + 0^2 = 153 * 425` con `85^2 = 17 * 425`, mostrando necesidad de `<`)
    y testigo de optimalidad exacta de la cota `F ≥ 43` (`1800 * 1^2 + 7^2 = 43^2`). -/
theorem agudeza_y_necesidad_767 :
    (25 * (2601 : Int) = 9 * 85 ^ 2 + 0 ^ 2 ∧ 25 * (2601 : Int) = 153 * 425 ∧ (85 : Int) ^ 2 = 17 * 425) ∧
    (1800 * (1 : Int) ^ 2 + 7 ^ 2 = 43 ^ 2 ∧ 42 ^ 2 < (1800 : Int) ∧ (1800 : Int) < 43 ^ 2) := by
  decide

/-- Motor 6 (Teorema Maestro del paquete #767): reúne el Teorema #767, el encajonamiento completo,
    la cónica reducida con `43 ≤ F` y los testigos de agudeza y optimalidad. -/
theorem teorema_maestro_767
    (G u_tilde K_A L_A u96 l4 F : Int)
    (h_norma : 25 * G = 9 * K_A ^ 2 + L_A ^ 2)
    (h_eq : 25 * G = 17 * F ^ 2 + 8 * K_A ^ 2)
    (h_G : G = u_tilde ^ 2 + F ^ 2)
    (hu_div : u_tilde = 96 * u96)
    (hL_div : L_A = 4 * l4)
    (hu96 : u96 ≠ 0)
    (hL : L_A ≠ 0)
    (hF_nn : 0 ≤ F) :
    (F ^ 2 < K_A ^ 2 ∧ K_A ^ 2 < 17 * F ^ 2 ∧ L_A ^ 2 < 16 * F ^ 2) ∧
    (1800 * u96 ^ 2 + l4 ^ 2 = F ^ 2 ∧ 43 ≤ F) ∧
    (1800 * (1 : Int) ^ 2 + 7 ^ 2 = 43 ^ 2) := by
  have hu : u_tilde ≠ 0 := by omega
  have henc := encajonamiento_completo_N17_mG25 G u_tilde K_A L_A F h_norma h_eq h_G hu hL
  have hcon := (puente_identidad_conica_N17_mG25 G u_tilde K_A L_A F h_norma h_eq h_G).2.1
  have ⟨hred, _, h43⟩ := conica_reducida_1800_y_cota_F43 u_tilde L_A u96 l4 F hcon hu_div hL_div hu96 hF_nn
  exact ⟨henc, ⟨hred, h43⟩, agudeza_y_necesidad_767.2.1⟩

#print axioms CuadradosMagicos3x3.Nivel3.Seccion8_42.cota_KA_sq_en_N17_mG25
#print axioms puente_identidad_conica_N17_mG25
#print axioms encajonamiento_completo_N17_mG25
#print axioms conica_reducida_1800_y_cota_F43
#print axioms cierre_F25_mG25_767
#print axioms agudeza_y_necesidad_767
#print axioms teorema_maestro_767

end MILO.Teorema767
