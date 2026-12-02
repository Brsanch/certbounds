.PHONY: site site-preview clean-site test check

OUT ?= site/_build
HOST ?= 127.0.0.1
PORT ?= 8000

site:
	./certify site --out "$(OUT)"

site-preview:
	./certify site --out "$(OUT)" --serve --host "$(HOST)" --port "$(PORT)"

clean-site:
	rm -rf "$(OUT)"

test:
	.venv/bin/pytest -q

check:
	.venv/bin/python checkers/check_schema_and_policy.py --all
	./certify site --out "$(OUT)"
	.venv/bin/python checkers/check_schema_and_policy.py "$(OUT)"
	./certify verify-diff
