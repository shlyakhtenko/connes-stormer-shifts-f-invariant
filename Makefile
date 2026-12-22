.PHONY: check report verify
check:
	python3 scripts/audit.py
	python3 scripts/render.py
	python3 scripts/test.py


report:
	python3 scripts/render.py

verify:
	python3 scripts/render.py --check
	python3 scripts/test.py
